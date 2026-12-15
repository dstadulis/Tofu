import XCTest
import Security
@testable import Tofu

class AccountTests: XCTestCase {
    func testInitWithURL() {
        var account = Account(url: URL(
            string: "otpauth://totp/Example:alice@example.com?secret=JBSWY3DPEHPK3PXP&issuer=Example")!)
        XCTAssertEqual(account?.name, "alice@example.com")
        XCTAssertEqual(account?.issuer, "Example")
        XCTAssertEqual(account?.password.timeBased, true)
        XCTAssertEqual(account?.password.secret, Data(base32Encoded: "JBSWY3DPEHPK3PXP")!)
        XCTAssertEqual(account?.password.algorithm, .sha1)
        XCTAssertEqual(account?.password.digits, 6)
        XCTAssertEqual(account?.password.period, 30)
        
        account = Account(url: URL(
            string: "otpauth://hotp/Example:alice@example.com?secret=JBSWY3DPEHPK3PXP&issuer=Example&counter=1")!)
        XCTAssertEqual(account?.name, "alice@example.com")
        XCTAssertEqual(account?.issuer, "Example")
        XCTAssertEqual(account?.password.timeBased, false)
        XCTAssertEqual(account?.password.secret, Data(base32Encoded: "JBSWY3DPEHPK3PXP")!)
        XCTAssertEqual(account?.password.algorithm, .sha1)
        XCTAssertEqual(account?.password.digits, 6)
        XCTAssertEqual(account?.password.counter, 1)
        
        account = Account(url: URL(
            string: "otpauth://totp/alice@example.com?secret=JBSWY3DPEHPK3PXP")!)
        XCTAssertEqual(account?.name, "alice@example.com")
        
        account = Account(url: URL(
            string: "otpauth://totp/Example%3Aalice@example.com?secret=JBSWY3DPEHPK3PXP")!)
        XCTAssertEqual(account?.name, "alice@example.com")
        
        account = Account(url: URL(
            string: "otpauth://totp/Example:%20%20alice@example.com?secret=JBSWY3DPEHPK3PXP")!)
        XCTAssertEqual(account?.name, "alice@example.com")
        
        account = Account(url: URL(
            string: "otpauth://totp/Example%3A%20%20alice@example.com?secret=JBSWY3DPEHPK3PXP")!)
        XCTAssertEqual(account?.name, "alice@example.com")
        
        account = Account(url: URL(
            string: "otpauth://totp/example.com/alice?secret=JBSWY3DPEHPK3PXP")!)
        XCTAssertEqual(account?.name, "example.com/alice")
        
        account = Account(url: URL(
            string: "otpauth://totp/Example:alice@example.com?secret=JBSWY3DPEHPK3PXP")!)
        XCTAssertEqual(account?.issuer, "Example")
        
        account = Account(url: URL(string: "otpauth://totp/alice@example.com")!)
        XCTAssertNil(account)
        
        account = Account(url: URL(string: "otpauth://totp/alice@example.com?secret=AAA")!)
        XCTAssertNil(account)
        
        account = Account(url: URL(
            string: "otpauth://totp/alice@example.com?secret=JBSWY3DPEHPK3PXP&algorithm=SHA1")!)
        XCTAssertEqual(account?.password.algorithm, .sha1)
        
        account = Account(url: URL(
            string: "otpauth://totp/alice@example.com?secret=JBSWY3DPEHPK3PXP&algorithm=SHA256")!)
        XCTAssertEqual(account?.password.algorithm, .sha256)
        
        account = Account(url: URL(
            string: "otpauth://totp/alice@example.com?secret=JBSWY3DPEHPK3PXP&algorithm=SHA512")!)
        XCTAssertEqual(account?.password.algorithm, .sha512)
        
        account = Account(url: URL(
            string: "otpauth://totp/alice@example.com?secret=JBSWY3DPEHPK3PXP&digits=6")!)
        XCTAssertEqual(account?.password.digits, 6)
        
        account = Account(url: URL(
            string: "otpauth://totp/alice@example.com?secret=JBSWY3DPEHPK3PXP&digits=8")!)
        XCTAssertEqual(account?.password.digits, 8)
        
        account = Account(url: URL(
            string: "otpauth://hotp/Example:alice@example.com?secret=JBSWY3DPEHPK3PXP")!)
        XCTAssertEqual(account?.password.timeBased, false)
        XCTAssertEqual(account?.password.digits, 6)
        XCTAssertEqual(account?.password.counter, 0)
        
        account = Account(url: URL(
            string: "otpauth://totp/alice@example.com?secret=JBSWY3DPEHPK3PXP&period=60")!)
        XCTAssertEqual(account?.password.period, 60)
    }
    
    func testDescription() {
        let account = Account()
        
        account.name =  "test@example.com"
        account.issuer = "Example"
        XCTAssertEqual(account.description, "Example (test@example.com)")
        
        account.name =  "test@example.com"
        account.issuer = nil
        XCTAssertEqual(account.description, "test@example.com")
        
        account.name =  "test@example.com"
        account.issuer = ""
        XCTAssertEqual(account.description, "test@example.com")
        
        account.name =  nil
        account.issuer = "Example"
        XCTAssertEqual(account.description, "Example")
        
        account.name =  ""
        account.issuer = "Example"
        XCTAssertEqual(account.description, "Example")
        
        account.name =  nil
        account.issuer = nil
        XCTAssertEqual(account.description, "")
        
        account.name =  ""
        account.issuer = ""
        XCTAssertEqual(account.description, "")
    }

    func testKeychainItemSecrecyAndAttributes() throws {
        let keychain = Keychain()
        let account = Account()
        account.issuer = "SensitiveIssuer"
        account.name = "sensitive.user@example.com"
        account.password.secret = Data(base32Encoded: "JBSWY3DPEHPK3PXP")!
        account.password.algorithm = .sha1
        account.password.timeBased = true
        account.password.period = 30
        account.password.digits = 6

        XCTAssertTrue(keychain.insertAccount(account))
        defer { _ = keychain.deleteAccount(account) }

        let persistentRef = try XCTUnwrap(account.persistentRef)
        let attrQuery: [String: Any] = [
            kSecClass as String: kSecClassGenericPassword,
            kSecValuePersistentRef as String: persistentRef,
            kSecReturnAttributes as String: true,
        ]
        var attrResult: AnyObject?
        XCTAssertEqual(SecItemCopyMatching(attrQuery as CFDictionary, &attrResult), errSecSuccess)
        let attributes = try XCTUnwrap(attrResult as? [String: Any])

        XCTAssertEqual(attributes[kSecAttrAccessible as String] as? String,
                       kSecAttrAccessibleWhenUnlockedThisDeviceOnly as String,
                       "Keychain items must use ThisDeviceOnly accessibility")

        let syncValue = attributes[kSecAttrSynchronizable as String] as? Bool
        XCTAssertNotEqual(syncValue, true, "Keychain items must not be synchronizable")

        let service = attributes[kSecAttrService as String] as? String
        XCTAssertFalse(service?.isEmpty ?? true, "Keychain items must set a dedicated kSecAttrService")

        let attrAccount = try XCTUnwrap(attributes[kSecAttrAccount as String] as? String)
        XCTAssertNotNil(UUID(uuidString: attrAccount),
                        "kSecAttrAccount must be a pure UUID without PID/host metadata (got \(attrAccount))")

        let desc = attributes[kSecAttrDescription as String] as? String ?? ""
        XCTAssertTrue(desc.isEmpty, "kSecAttrDescription must not store plaintext account PII (got \(desc))")
        XCTAssertFalse(desc.contains("SensitiveIssuer"))
        XCTAssertFalse(desc.contains("sensitive.user@example.com"))

        // Verify updateAccount also preserves ThisDeviceOnly and never writes PII to kSecAttrDescription
        account.name = "updated.user@example.com"
        XCTAssertTrue(keychain.updateAccount(account))

        var updatedResult: AnyObject?
        XCTAssertEqual(SecItemCopyMatching(attrQuery as CFDictionary, &updatedResult), errSecSuccess)
        let updatedAttrs = try XCTUnwrap(updatedResult as? [String: Any])
        XCTAssertEqual(updatedAttrs[kSecAttrAccessible as String] as? String,
                       kSecAttrAccessibleWhenUnlockedThisDeviceOnly as String)
        let updatedDesc = updatedAttrs[kSecAttrDescription as String] as? String ?? ""
        XCTAssertTrue(updatedDesc.isEmpty, "updateAccount must not write PII to kSecAttrDescription")
    }

    func testKeychainReadsLegacyItemWithoutService() throws {
        let legacyAccount = Account()
        legacyAccount.issuer = "LegacyIssuer"
        legacyAccount.name = "legacy-\(UUID().uuidString)@example.com"
        legacyAccount.password.secret = Data(base32Encoded: "JBSWY3DPEHPK3PXP")!
        legacyAccount.password.timeBased = true

        let archived = try NSKeyedArchiver.archivedData(withRootObject: legacyAccount, requiringSecureCoding: true)
        var versionedData = Data([2])
        versionedData.append(archived)

        let addQuery: [String: Any] = [
            kSecClass as String: kSecClassGenericPassword,
            kSecAttrAccount as String: ProcessInfo().globallyUniqueString,
            kSecAttrDescription as String: legacyAccount.description,
            kSecValueData as String: versionedData,
            kSecAttrAccessible as String: kSecAttrAccessibleWhenUnlocked,
            kSecReturnPersistentRef as String: true,
        ]
        var refResult: AnyObject?
        XCTAssertEqual(SecItemAdd(addQuery as CFDictionary, &refResult), errSecSuccess)
        let persistentRef = try XCTUnwrap(refResult as? Data)
        defer {
            let deleteQuery: [String: Any] = [
                kSecClass as String: kSecClassGenericPassword,
                kSecValuePersistentRef as String: persistentRef,
            ]
            SecItemDelete(deleteQuery as CFDictionary)
        }

        let keychain = Keychain()
        let loadedLegacy = try XCTUnwrap(
            keychain.accounts.first(where: { $0.name == legacyAccount.name }),
            "Keychain.accounts must remain backwards-compatible with legacy items lacking kSecAttrService"
        )

        // Updating a legacy item must preserve persistentRef stability, upgrade accessibility, and scrub PII description
        let updatedName = "legacy-updated-\(UUID().uuidString)@example.com"
        loadedLegacy.name = updatedName
        XCTAssertTrue(keychain.updateAccount(loadedLegacy),
                      "Keychain.updateAccount must succeed on legacy items lacking kSecAttrService")

        let legacyAttrQuery: [String: Any] = [
            kSecClass as String: kSecClassGenericPassword,
            kSecValuePersistentRef as String: persistentRef,
            kSecReturnAttributes as String: true,
        ]
        var legacyAttrResult: AnyObject?
        XCTAssertEqual(SecItemCopyMatching(legacyAttrQuery as CFDictionary, &legacyAttrResult), errSecSuccess,
                       "Original persistentRef must remain valid after updating a legacy Keychain item")
        let migratedAttrs = try XCTUnwrap(legacyAttrResult as? [String: Any])
        XCTAssertEqual(migratedAttrs[kSecAttrAccessible as String] as? String,
                       kSecAttrAccessibleWhenUnlockedThisDeviceOnly as String)
        XCTAssertEqual(migratedAttrs[kSecAttrDescription as String] as? String ?? "", "")
        XCTAssertFalse((migratedAttrs[kSecAttrService as String] as? String)?.isEmpty ?? true)
        XCTAssertTrue(keychain.accounts.contains(where: { $0.name == updatedName }))
    }
}
