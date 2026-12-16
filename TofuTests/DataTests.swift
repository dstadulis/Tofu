import XCTest
import CryptoKit
import CommonCrypto
@testable import Tofu

class DataTests: XCTestCase {
    func testInitBase32Encoded() {
        let examples: [(encoded: String, decoded: String)] = [
            ("", ""),
            ("MY======", "f"),
            ("MZXQ====", "fo"),
            ("MZXW6===", "foo"),
            ("MZXW6YQ=", "foob"),
            ("MZXW6YTB", "fooba"),
            ("MZXW6YTBOI======", "foobar"),
            ("MY", "f"),
            ("MZXQ", "fo"),
            ("MZXW6", "foo"),
            ("MZXW6YQ", "foob"),
            ("MZXW6YTB", "fooba"),
            ("MZXW6YTBOI", "foobar"),
            ("mzxw6ytboi", "foobar"),
        ]
        
        for example in examples {
            let actual = Data(base32Encoded: example.encoded)
            let expected = example.decoded.data(using: .ascii)

            XCTAssertEqual(actual, expected)
        }
        
        XCTAssertNil(Data(base32Encoded: "1")) // Invalid character
        XCTAssertNil(Data(base32Encoded: "A")) // Invalid length
        XCTAssertNil(Data(base32Encoded: "AAA"))
        XCTAssertNil(Data(base32Encoded: "AAAAAA"))
        XCTAssertNil(Data(base32Encoded: "MY==")) // Invalid padding
        XCTAssertNil(Data(base32Encoded: "MY====="))
        XCTAssertNil(Data(base32Encoded: "MZXW6Y==="))
    }

    func testExportRoundTrip() throws {
        let interop = ExternalDataInterop()

        let account1 = Account()
        account1.name = "Test"
        account1.issuer = "Xcode"
        account1.password.algorithm = .sha1
        account1.password.secret = Data(base32Encoded: "aaaaaaa")!
        account1.password.timeBased = true
        account1.password.period = 30
        account1.password.digits = 6

        let account2 = Account()
        account2.name = "Test 2"
        account2.issuer = "Xcode"
        account2.password.algorithm = .sha1
        account2.password.secret = Data(base32Encoded: "bbbbbbb")!
        account2.password.timeBased = true
        account2.password.period = 30
        account2.password.digits = 6

        XCTAssertNotEqual(account1, account2)

        let sourceAccounts: [Account] = [account1, account2]
        let encryptedAccounts = try interop.encryptedData(for: sourceAccounts, with: "12345678")
        let decryptedAccounts = try interop.decryptAccounts(from: encryptedAccounts, with: "12345678")
        XCTAssertEqual(sourceAccounts, decryptedAccounts)
        XCTAssertThrowsError(try interop.decryptAccounts(from: encryptedAccounts, with: "87654321"))
    }
}

@objc(ExportContainerInspector)
private final class ExportContainerInspector: NSObject, NSSecureCoding {
    static var supportsSecureCoding: Bool { true }

    let salt: Data
    let rounds: Int
    let algorithm: Int
    let payload: Data

    init(salt: Data, rounds: Int, algorithm: Int, payload: Data) {
        self.salt = salt
        self.rounds = rounds
        self.algorithm = algorithm
        self.payload = payload
    }

    required init?(coder: NSCoder) {
        guard let salt = coder.decodeObject(of: NSData.self, forKey: "salt") as? Data,
              let payload = coder.decodeObject(of: NSData.self, forKey: "payload") as? Data else {
            return nil
        }
        self.salt = salt
        self.rounds = coder.decodeInteger(forKey: "rounds")
        self.algorithm = coder.decodeInteger(forKey: "algorithm")
        self.payload = payload
    }

    func encode(with coder: NSCoder) {
        coder.encode(salt, forKey: "salt")
        coder.encode(rounds, forKey: "rounds")
        coder.encode(algorithm, forKey: "algorithm")
        coder.encode(payload, forKey: "payload")
    }
}

extension DataTests {
    private func inspectExportedContainer(_ data: Data) throws -> ExportContainerInspector {
        let unarchiver = try NSKeyedUnarchiver(forReadingFrom: data)
        unarchiver.requiresSecureCoding = true
        unarchiver.setClass(ExportContainerInspector.self, forClassName: "EncryptedAccountContainer")
        return try XCTUnwrap(
            unarchiver.decodeObject(of: ExportContainerInspector.self, forKey: NSKeyedArchiveRootObjectKey)
        )
    }

    private func archiveInspectedContainer(_ container: ExportContainerInspector) -> Data {
        let archiver = NSKeyedArchiver(requiringSecureCoding: true)
        archiver.setClassName("EncryptedAccountContainer", for: ExportContainerInspector.self)
        archiver.encode(container, forKey: NSKeyedArchiveRootObjectKey)
        archiver.finishEncoding()
        return archiver.encodedData
    }

    private func deriveTestPBKDF2Key(password: String, salt: Data, rounds: Int) throws -> SymmetricKey {
        let passwordData = Data(password.utf8)
        var derived = Data(repeating: 0, count: 32)
        let status: Int32 = derived.withUnsafeMutableBytes { keyBytes in
            salt.withUnsafeBytes { saltBytes in
                CCKeyDerivationPBKDF(
                    CCPBKDFAlgorithm(kCCPBKDF2),
                    password,
                    passwordData.count,
                    saltBytes.baseAddress!.assumingMemoryBound(to: UInt8.self),
                    salt.count,
                    CCPseudoRandomAlgorithm(kCCPRFHmacAlgSHA256),
                    UInt32(rounds),
                    keyBytes.baseAddress!.assumingMemoryBound(to: UInt8.self),
                    32
                )
            }
        }
        XCTAssertEqual(status, Int32(kCCSuccess))
        return SymmetricKey(data: derived)
    }

    private func makeMigrationTestAccount() -> Account {
        let account = Account()
        account.name = "alice@example.com"
        account.issuer = "Example"
        account.password.algorithm = .sha1
        account.password.secret = Data(base32Encoded: "JBSWY3DPEHPK3PXP")!
        account.password.timeBased = true
        account.password.period = 30
        account.password.digits = 6
        return account
    }

    func testMigrationExportUsesCSPRNGSalt() throws {
        let interop = ExternalDataInterop()
        let accounts = [makeMigrationTestAccount()]
        var uuidV4BitPatternCount = 0

        for _ in 0..<20 {
            let exported = try interop.encryptedData(for: accounts, with: "12345678")
            let container = try inspectExportedContainer(exported)
            XCTAssertEqual(container.salt.count, 16)
            if (container.salt[6] & 0xF0) == 0x40 && (container.salt[8] & 0xC0) == 0x80 {
                uuidV4BitPatternCount += 1
            }
        }

        // P(all 20 match 6 fixed UUIDv4 bits under true CSPRNG) = (1/64)^20 = 2^-120
        XCTAssertLessThan(uuidV4BitPatternCount, 20,
                          "All 20 export salts had fixed UUIDv4 version/variant bits instead of CSPRNG bytes")
    }

    func testMigrationExportAuthenticatesHeaderAAD() throws {
        let interop = ExternalDataInterop()
        let passcode = "12345678"
        let exported = try interop.encryptedData(for: [makeMigrationTestAccount()], with: passcode)
        let container = try inspectExportedContainer(exported)

        let key = try deriveTestPBKDF2Key(password: passcode, salt: container.salt, rounds: container.rounds)
        let sealedBox = try AES.GCM.SealedBox(combined: container.payload)

        // Opening WITHOUT AAD must fail because header (algorithm, rounds, salt) must be bound as AAD
        XCTAssertThrowsError(try AES.GCM.open(sealedBox, using: key),
                             "AES-GCM ciphertext must authenticate header AAD so opening without AAD fails")

        // Header downgrade tampering (rewriting algorithm to legacy 0) must fail decryption
        let downgraded = ExportContainerInspector(salt: container.salt,
                                                  rounds: container.rounds,
                                                  algorithm: 0,
                                                  payload: container.payload)
        let downgradedData = archiveInspectedContainer(downgraded)
        XCTAssertThrowsError(try interop.decryptAccounts(from: downgradedData, with: passcode),
                             "Downgrading container algorithm header to 0 must fail AAD authentication")
    }

    func testMigrationImportSupportsLegacyV0Archive() throws {
        let interop = ExternalDataInterop()
        let passcode = "12345678"
        let account = makeMigrationTestAccount()
        let encodedAccounts = try NSKeyedArchiver.archivedData(withRootObject: [account], requiringSecureCoding: true)

        let salt = Data(repeating: 0x5A, count: 16)
        let rounds = 600_000
        let key = try deriveTestPBKDF2Key(password: passcode, salt: salt, rounds: rounds)
        let legacyPayload = try XCTUnwrap(AES.GCM.seal(encodedAccounts, using: key).combined)

        let legacyContainer = ExportContainerInspector(salt: salt, rounds: rounds, algorithm: 0, payload: legacyPayload)
        let legacyArchiveData = archiveInspectedContainer(legacyContainer)

        let decrypted = try interop.decryptAccounts(from: legacyArchiveData, with: passcode)
        XCTAssertEqual(decrypted, [account], "Legacy algorithm 0 archives without AAD must remain decryptable")
    }
}
