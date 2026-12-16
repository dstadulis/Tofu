import CommonCrypto
import CryptoKit
import SwiftUI
import UIKit
import XCTest
@testable import Tofu

@objc(VULN02LegacyEncryptedContainer)
private final class VULN02LegacyEncryptedContainer: NSObject, NSSecureCoding {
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

    required init?(coder: NSCoder) { nil }

    func encode(with coder: NSCoder) {
        coder.encode(salt, forKey: "salt")
        coder.encode(rounds, forKey: "rounds")
        coder.encode(algorithm, forKey: "algorithm")
        coder.encode(payload, forKey: "payload")
    }
}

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
        let encryptedAccounts = try interop.encryptedData(for: sourceAccounts, with: "K9mP-4xQ7-vL2n-8wR5")
        let decryptedAccounts = try interop.decryptAccounts(from: encryptedAccounts, with: "K9mP-4xQ7-vL2n-8wR5")
        XCTAssertEqual(sourceAccounts, decryptedAccounts)
        XCTAssertThrowsError(try interop.decryptAccounts(from: encryptedAccounts, with: "Z3bT-9qW1-mN6p-2cX8"))
    }

    func testEncryptedDataRejectsLowEntropyPasscodesAndPreservesLegacyDecryption() throws {
        let interop = ExternalDataInterop()
        let account = Account()
        account.name = "alice@example.com"
        account.issuer = "Example"
        account.password.algorithm = .sha1
        account.password.secret = try XCTUnwrap(Data(base32Encoded: "JBSWY3DPEHPK3PXP"))
        account.password.timeBased = true
        account.password.period = 30
        account.password.digits = 6

        for weakPasscode in ["123456", "000000", "12345678", "shortpass", "1234567890123456"] {
            XCTAssertThrowsError(
                try interop.encryptedData(for: [account], with: weakPasscode),
                "ExternalDataInterop.encryptedData must reject low-entropy passcode '\(weakPasscode)'"
            ) { error in
                XCTAssertEqual(
                    error as? ExternalDataInterop.ExternalDataInteropError,
                    .invalidPasscode
                )
            }
        }

        let strongPassphrase = "K9mP-4xQ7-vL2n-8wR5"
        let encrypted = try interop.encryptedData(for: [account], with: strongPassphrase)
        let decrypted = try interop.decryptAccounts(from: encrypted, with: strongPassphrase)
        XCTAssertEqual(decrypted, [account])

        // Legacy 6-digit archives must remain decryptable so existing user backups are not lost.
        let legacyPasscode = "654321"
        let encodedAccounts = try NSKeyedArchiver.archivedData(withRootObject: [account], requiringSecureCoding: true)
        let salt = Data((0..<16).map { UInt8($0 + 1) })
        let rounds = 600_000
        var derivedKey = Data(repeating: 0, count: 32)
        let status = derivedKey.withUnsafeMutableBytes { keyBytes in
            salt.withUnsafeBytes { saltBytes in
                CCKeyDerivationPBKDF(
                    CCPBKDFAlgorithm(kCCPBKDF2),
                    legacyPasscode,
                    legacyPasscode.utf8.count,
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
        let sealed = try XCTUnwrap(AES.GCM.seal(encodedAccounts, using: SymmetricKey(data: derivedKey)).combined)
        let legacyContainer = VULN02LegacyEncryptedContainer(salt: salt, rounds: rounds, algorithm: 0, payload: sealed)
        let archiver = NSKeyedArchiver(requiringSecureCoding: true)
        archiver.setClassName("EncryptedAccountContainer", for: VULN02LegacyEncryptedContainer.self)
        archiver.encode(legacyContainer, forKey: NSKeyedArchiveRootObjectKey)
        archiver.finishEncoding()

        let legacyDecrypted = try interop.decryptAccounts(from: archiver.encodedData, with: legacyPasscode)
        XCTAssertEqual(legacyDecrypted, [account])
    }

    @MainActor
    func testImportPasscodeViewSupportsAlphanumericSecurePassphrases() throws {
        let context = MigrationImportStep.Context(existingAccounts: [], encryptedImportAccounts: Data())
        let view = ImportPasscodeEnteringView(context: context, completionHandler: { _, _ in })

        let windowScene = try XCTUnwrap(
            UIApplication.shared.connectedScenes.compactMap { $0 as? UIWindowScene }.first
        )
        let previousKeyWindow = windowScene.windows.first { $0.isKeyWindow }
        let window = UIWindow(windowScene: windowScene)
        window.frame = CGRect(x: 0, y: 0, width: 390, height: 844)
        let host = UIHostingController(rootView: view)
        window.rootViewController = host
        window.makeKeyAndVisible()
        window.layoutIfNeeded()
        defer {
            window.isHidden = true
            window.rootViewController = nil
            previousKeyWindow?.makeKeyAndVisible()
        }

        func findTextField(in root: UIView) -> UITextField? {
            if let field = root as? UITextField { return field }
            for subview in root.subviews {
                if let field = findTextField(in: subview) { return field }
            }
            return nil
        }

        var foundField: UITextField?
        let deadline = Date().addingTimeInterval(1.0)
        while foundField == nil, Date() < deadline {
            RunLoop.main.run(until: Date().addingTimeInterval(0.02))
            foundField = findTextField(in: host.view)
        }
        let textField = try XCTUnwrap(foundField)

        XCTAssertTrue(
            textField.isSecureTextEntry,
            "Import passcode input must use SecureField rather than plaintext TextField"
        )
        XCTAssertNotEqual(
            textField.keyboardType,
            .numberPad,
            "Import passcode input must allow alphanumeric passphrases rather than numeric-only PINs"
        )
        XCTAssertEqual(
            textField.autocorrectionType,
            .no,
            "Import passcode input must disable autocorrection"
        )
    }
}
