import XCTest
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

@objc(MalformedMigrationContainer)
private final class MalformedMigrationContainer: NSObject, NSSecureCoding {
    static var supportsSecureCoding: Bool { true }

    let salt: Data?
    let rounds: Int?
    let algorithm: Int?
    let payload: Data?

    init(salt: Data?, rounds: Int?, algorithm: Int?, payload: Data?) {
        self.salt = salt
        self.rounds = rounds
        self.algorithm = algorithm
        self.payload = payload
    }

    required init?(coder: NSCoder) { nil }

    func encode(with coder: NSCoder) {
        if let salt { coder.encode(salt, forKey: "salt") }
        if let rounds { coder.encode(rounds, forKey: "rounds") }
        if let algorithm { coder.encode(algorithm, forKey: "algorithm") }
        if let payload { coder.encode(payload, forKey: "payload") }
    }
}

extension DataTests {
    private func archiveMalformedContainer(_ container: MalformedMigrationContainer) -> Data {
        let archiver = NSKeyedArchiver(requiringSecureCoding: true)
        archiver.setClassName("EncryptedAccountContainer", for: MalformedMigrationContainer.self)
        archiver.encode(container, forKey: NSKeyedArchiveRootObjectKey)
        archiver.finishEncoding()
        return archiver.encodedData
    }

    private func appearsValidMigrationDocument(_ container: MalformedMigrationContainer) throws -> Bool {
        let data = archiveMalformedContainer(container)
        let tempURL = FileManager.default.temporaryDirectory
            .appendingPathComponent("vuln03-\(UUID().uuidString).tofumigration")
        try data.write(to: tempURL)
        defer { try? FileManager.default.removeItem(at: tempURL) }
        return ExternalDataInterop.appearsToBeValidMigrationDocument(at: tempURL)
    }

    func testEncryptedAccountContainerRejectsMalformedParameters() throws {
        let validSalt = Data(repeating: 0xAA, count: 16)
        let validPayload = Data(repeating: 0xBB, count: 32)

        // KDF rounds below OWASP minimum (600,000)
        XCTAssertFalse(try appearsValidMigrationDocument(.init(salt: validSalt, rounds: 1, algorithm: 0, payload: validPayload)))
        XCTAssertFalse(try appearsValidMigrationDocument(.init(salt: validSalt, rounds: 599_999, algorithm: 0, payload: validPayload)))

        // KDF rounds above upper cap (10,000,000) and above UInt32.max (trap DoS)
        XCTAssertFalse(try appearsValidMigrationDocument(.init(salt: validSalt, rounds: 10_000_001, algorithm: 0, payload: validPayload)))
        XCTAssertFalse(try appearsValidMigrationDocument(.init(salt: validSalt, rounds: Int(UInt32.max) + 1, algorithm: 0, payload: validPayload)))

        // Empty and short (< 16 bytes) salts
        XCTAssertFalse(try appearsValidMigrationDocument(.init(salt: Data(), rounds: 600_000, algorithm: 0, payload: validPayload)))
        XCTAssertFalse(try appearsValidMigrationDocument(.init(salt: Data(repeating: 0xAA, count: 15), rounds: 600_000, algorithm: 0, payload: validPayload)))

        // Missing algorithm key (must not silently default to 0)
        XCTAssertFalse(try appearsValidMigrationDocument(.init(salt: validSalt, rounds: 600_000, algorithm: nil, payload: validPayload)))

        // Empty encrypted payload
        XCTAssertFalse(try appearsValidMigrationDocument(.init(salt: validSalt, rounds: 600_000, algorithm: 0, payload: Data())))

        // Valid boundary containers must remain accepted
        XCTAssertTrue(try appearsValidMigrationDocument(.init(salt: validSalt, rounds: 600_000, algorithm: 0, payload: validPayload)))
        XCTAssertTrue(try appearsValidMigrationDocument(.init(salt: validSalt, rounds: 10_000_000, algorithm: 0, payload: validPayload)))

        // decryptAccounts must fail with invalidData before invoking PBKDF2
        let lowRoundsData = archiveMalformedContainer(.init(salt: validSalt, rounds: 1, algorithm: 0, payload: validPayload))
        XCTAssertThrowsError(try ExternalDataInterop().decryptAccounts(from: lowRoundsData, with: "12345678")) { error in
            XCTAssertEqual(error as? ExternalDataInterop.ExternalDataInteropError, .invalidData,
                           "Expected ExternalDataInteropError.invalidData before KDF, got \(error)")
        }
    }
}
