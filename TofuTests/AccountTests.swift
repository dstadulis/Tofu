import ObjectiveC.runtime
import UIKit
import XCTest
@testable import Tofu

@objc(VULN01ArchivedAccountPayload)
private final class VULN01ArchivedAccountPayload: NSObject, NSSecureCoding {
    static var supportsSecureCoding: Bool { true }
    let counter: Int32
    let secret: Data

    init(counter: Int32, secret: Data) {
        self.counter = counter
        self.secret = secret
    }

    required init?(coder: NSCoder) { nil }

    func encode(with coder: NSCoder) {
        coder.encode(false, forKey: "timeBased")
        coder.encode(Algorithm.sha1.rawValue, forKey: "algorithm")
        coder.encode(Int32(6), forKey: "digits")
        coder.encode(secret, forKey: "secret")
        coder.encode(counter, forKey: "counter")
        coder.encode(Int32(30), forKey: "period")
        coder.encode("alice@example.com", forKey: "name")
        coder.encode("Example", forKey: "issuer")
    }
}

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

    func testInitWithURLRejectsNegativeCounterAndNonOtpauthSchemes() {
        let negativeCounterURL = URL(
            string: "otpauth://hotp/Example:alice@example.com?secret=JBSWY3DPEHPK3PXP&counter=-1"
        )!
        XCTAssertNil(
            Account(url: negativeCounterURL),
            "Negative HOTP counter must be rejected to prevent launch-brick UInt64 trap"
        )

        let migrateSchemeURL = URL(
            string: "tofu2-migrate://totp/Example:alice@example.com?secret=JBSWY3DPEHPK3PXP"
        )!
        XCTAssertNil(
            Account(url: migrateSchemeURL),
            "Non-otpauth URL scheme tofu2-migrate:// must not parse as an OTP account"
        )

        let httpsSchemeURL = URL(
            string: "https://totp/Example:alice@example.com?secret=JBSWY3DPEHPK3PXP"
        )!
        XCTAssertNil(
            Account(url: httpsSchemeURL),
            "Non-otpauth URL scheme https:// must not parse as an OTP account"
        )
    }

    func testSecureCodingRejectsNegativeCounterAccount() throws {
        let secret = try XCTUnwrap(Data(base32Encoded: "JBSWY3DPEHPK3PXP"))
        let payload = VULN01ArchivedAccountPayload(counter: -1, secret: secret)
        let archiver = NSKeyedArchiver(requiringSecureCoding: true)
        archiver.setClassName("Account", for: VULN01ArchivedAccountPayload.self)
        archiver.encode(payload, forKey: NSKeyedArchiveRootObjectKey)
        archiver.finishEncoding()

        let decoded = try? NSKeyedUnarchiver.unarchivedObject(ofClass: Account.self, from: archiver.encodedData)
        XCTAssertNil(
            decoded,
            "Account.init?(coder:) must reject negative HOTP counter values"
        )
    }

    @MainActor
    func testSceneDelegateRequiresConfirmationBeforeImportingURLAccount() throws {
        let uniqueName = "vuln01-\(UUID().uuidString)@example.com"
        let importURL = try XCTUnwrap(
            URL(string: "otpauth://totp/Example:\(uniqueName)?secret=JBSWY3DPEHPK3PXP&issuer=Example")
        )
        let keychain = Keychain()
        defer {
            for account in keychain.accounts where account.name == uniqueName {
                _ = keychain.deleteAccount(account)
            }
        }

        let storyboard = UIStoryboard(name: "Main", bundle: Bundle(for: AccountsViewController.self))
        let nav = try XCTUnwrap(storyboard.instantiateInitialViewController() as? UINavigationController)
        let accountsVC = try XCTUnwrap(nav.viewControllers.first as? AccountsViewController)
        let windowScene = try XCTUnwrap(
            UIApplication.shared.connectedScenes.compactMap { $0 as? UIWindowScene }.first
        )
        let previousKeyWindow = windowScene.windows.first { $0.isKeyWindow }
        let window = UIWindow(windowScene: windowScene)
        window.frame = CGRect(x: 0, y: 0, width: 390, height: 844)
        window.rootViewController = nav
        window.makeKeyAndVisible()
        window.layoutIfNeeded()
        accountsVC.loadViewIfNeeded()
        defer {
            nav.presentedViewController?.dismiss(animated: false)
            window.isHidden = true
            window.rootViewController = nil
            previousKeyWindow?.makeKeyAndVisible()
        }

        let rawContext = try XCTUnwrap(class_createInstance(UIOpenURLContext.self, 0) as? UIOpenURLContext)
        rawContext.setValue(importURL, forKey: "_URL")

        let sceneDelegate = SceneDelegate()
        sceneDelegate.window = window
        sceneDelegate.scene(windowScene, openURLContexts: [rawContext])
        RunLoop.main.run(until: Date().addingTimeInterval(0.1))

        let insertedImmediately = keychain.accounts.contains { $0.name == uniqueName }
        XCTAssertFalse(
            insertedImmediately,
            "SceneDelegate must require explicit user confirmation before writing an external URL account to Keychain"
        )

        let alert = nav.presentedViewController as? UIAlertController
        XCTAssertNotNil(alert, "SceneDelegate must present a confirmation alert before importing a URL account")
        XCTAssertTrue(
            alert?.actions.contains(where: { $0.style == .cancel }) ?? false,
            "URL import confirmation alert must provide a Cancel action"
        )
    }
}
