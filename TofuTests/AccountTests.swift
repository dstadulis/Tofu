import XCTest
import Security
import UIKit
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

    @MainActor
    func testEmptySecretRejectedAcrossCodingKeychainAndCreation() throws {
        // 1. Account.init?(coder:) must reject empty secret
        let emptyAccount = Account()
        emptyAccount.name = "empty@example.com"
        emptyAccount.issuer = "Example"
        emptyAccount.password.secret = Data()
        emptyAccount.password.algorithm = .sha1
        emptyAccount.password.timeBased = true
        emptyAccount.password.period = 30
        emptyAccount.password.digits = 6

        let archivedV2 = try NSKeyedArchiver.archivedData(withRootObject: emptyAccount, requiringSecureCoding: true)
        let unarchivedV2 = try? NSKeyedUnarchiver.unarchivedObject(ofClass: Account.self, from: archivedV2)
        XCTAssertNil(unarchivedV2, "Account.init?(coder:) must reject empty secrets")

        // 2. Keychain.insertAccount must refuse persisting empty-secret accounts
        let keychain = Keychain()
        let inserted = keychain.insertAccount(emptyAccount)
        if inserted {
            _ = keychain.deleteAccount(emptyAccount)
        }
        XCTAssertFalse(inserted, "Keychain must reject inserting an account with an empty secret")

        // 3. Legacy V1 Keychain unarchiving must reject empty secrets
        let marker = "vuln06-v1-empty-\(UUID().uuidString)"
        let v1Archiver = NSKeyedArchiver(requiringSecureCoding: true)
        v1Archiver.encode(Data(), forKey: "secret")
        v1Archiver.encode(Algorithm.sha1.rawValue, forKey: "algorithm")
        v1Archiver.encode(Int32(6), forKey: "digits")
        v1Archiver.encode(true, forKey: "timeBased")
        v1Archiver.encode(Int32(0), forKey: "counter")
        v1Archiver.encode(Int32(30), forKey: "period")
        v1Archiver.encode(marker, forKey: "name")
        v1Archiver.encode("V1Test", forKey: "issuer")
        v1Archiver.finishEncoding()

        var v1Blob = Data([1])
        v1Blob.append(v1Archiver.encodedData)

        let addQuery: [String: Any] = [
            kSecClass as String: kSecClassGenericPassword,
            kSecAttrAccount as String: marker,
            kSecValueData as String: v1Blob,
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
        XCTAssertFalse(keychain.accounts.contains(where: { $0.name == marker }),
                       "unarchiveV1AccountWithData must reject empty secrets")

        // 4. AccountCreationViewController.validate() must not enable Done for 0-byte decoded secrets
        let creationVC = AccountCreationViewController()
        let doneItem = UIBarButtonItem()
        let secretField = UITextField()
        let timeBasedSwitch = UISwitch()
        let periodCounterField = UITextField()
        creationVC.doneItem = doneItem
        creationVC.secretField = secretField
        creationVC.timeBasedSwitch = timeBasedSwitch
        creationVC.periodCounterField = periodCounterField
        timeBasedSwitch.isOn = true

        secretField.text = "========"
        creationVC.editingChangedForTextField(secretField)
        XCTAssertFalse(doneItem.isEnabled, "Empty/padding-only secret must keep Done disabled")

        secretField.text = "JBSWY3DPEHPK3PXP"
        creationVC.editingChangedForTextField(secretField)
        XCTAssertTrue(doneItem.isEnabled, "Valid non-empty Base32 secret must enable Done")
    }
}
