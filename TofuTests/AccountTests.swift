import UIKit
import XCTest
@testable import Tofu

private final class VULN10CreationSpy: AccountCreationDelegate {
    var createdAccounts: [Account] = []
    func createAccount(_ account: Account) {
        createdAccounts.append(account)
    }
    func createAccounts(_ accounts: [Account]) {
        createdAccounts.append(contentsOf: accounts)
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

    @MainActor
    private func presentAccountCreationController() throws -> (
        window: UIWindow,
        previousKeyWindow: UIWindow?,
        nav: UINavigationController,
        vc: AccountCreationViewController
    ) {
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

        accountsVC.performSegue(withIdentifier: "EnterManuallySegue", sender: accountsVC)
        let deadline = Date().addingTimeInterval(1.5)
        while nav.presentedViewController == nil || nav.presentedViewController?.transitionCoordinator != nil,
              Date() < deadline {
            RunLoop.main.run(until: Date().addingTimeInterval(0.02))
        }
        let presentedNav = try XCTUnwrap(nav.presentedViewController as? UINavigationController)
        let creationVC = try XCTUnwrap(presentedNav.topViewController as? AccountCreationViewController)
        creationVC.loadViewIfNeeded()
        return (window, previousKeyWindow, nav, creationVC)
    }

    @MainActor
    func testManualCreationRejectsInvalidPeriodCounterAndEmptyBase32Secret() throws {
        let env = try presentAccountCreationController()
        defer {
            env.nav.presentedViewController?.dismiss(animated: false)
            env.window.isHidden = true
            env.window.rootViewController = nil
            env.previousKeyWindow?.makeKeyAndVisible()
        }
        let vc = env.vc

        // Padding-only Base32 decodes to empty Data() and must not enable Done.
        vc.secretField.text = "========"
        vc.timeBasedSwitch.isOn = true
        vc.periodCounterField.text = ""
        vc.editingChangedForTextField(vc.secretField)
        XCTAssertFalse(
            vc.doneItem.isEnabled,
            "Padding-only Base32 secret decoding to 0 bytes must not enable Done"
        )

        // Valid secret, invalid TOTP periods.
        vc.secretField.text = "JBSWY3DPEHPK3PXP"
        for badPeriod in ["0", "-1", "30.9", "2147483648", "999999"] {
            vc.periodCounterField.text = badPeriod
            vc.editingChangedForTextField(vc.periodCounterField)
            XCTAssertFalse(
                vc.doneItem.isEnabled,
                "Invalid TOTP period '\(badPeriod)' must keep Done disabled"
            )
        }
        vc.periodCounterField.text = "30"
        vc.editingChangedForTextField(vc.periodCounterField)
        XCTAssertTrue(vc.doneItem.isEnabled)

        // Valid secret, invalid HOTP counters.
        vc.timeBasedSwitch.isOn = false
        for badCounter in ["-1", "5.5", "2147483648"] {
            vc.periodCounterField.text = badCounter
            vc.editingChangedForTextField(vc.periodCounterField)
            XCTAssertFalse(
                vc.doneItem.isEnabled,
                "Invalid HOTP counter '\(badCounter)' must keep Done disabled"
            )
        }
        vc.periodCounterField.text = "42"
        vc.editingChangedForTextField(vc.periodCounterField)
        XCTAssertTrue(vc.doneItem.isEnabled)
    }

    @MainActor
    func testManualCreationSwitchToggleValidatesSynchronouslyWithout200msRace() throws {
        let env = try presentAccountCreationController()
        defer {
            env.nav.presentedViewController?.dismiss(animated: false)
            env.window.isHidden = true
            env.window.rootViewController = nil
            env.previousKeyWindow?.makeKeyAndVisible()
        }
        let vc = env.vc

        vc.secretField.text = "JBSWY3DPEHPK3PXP"
        vc.timeBasedSwitch.isOn = false
        vc.periodCounterField.text = "not-a-number"
        vc.editingChangedForTextField(vc.periodCounterField)
        XCTAssertFalse(vc.doneItem.isEnabled)

        // Switch to TOTP (default empty period = 30 -> valid).
        vc.timeBasedSwitch.isOn = true
        vc.valueChangedForTimeBasedSwitch()
        RunLoop.main.run(until: Date().addingTimeInterval(0.3))
        XCTAssertTrue(vc.doneItem.isEnabled)

        // Switch back to HOTP (restores "not-a-number"): Done must be disabled immediately (0ms).
        vc.timeBasedSwitch.isOn = false
        vc.valueChangedForTimeBasedSwitch()
        XCTAssertFalse(
            vc.doneItem.isEnabled,
            "Switching back to invalid HOTP counter must disable Done synchronously without a 200ms race"
        )
    }

    @MainActor
    func testManualCreationDoubleTapDoneCreatesAccountAtMostOnce() throws {
        let env = try presentAccountCreationController()
        defer {
            env.nav.presentedViewController?.dismiss(animated: false)
            env.window.isHidden = true
            env.window.rootViewController = nil
            env.previousKeyWindow?.makeKeyAndVisible()
        }
        let vc = env.vc
        let spy = VULN10CreationSpy()
        vc.delegate = spy

        vc.nameField.text = "alice@example.com"
        vc.issuerField.text = "Example"
        vc.secretField.text = "JBSWY3DPEHPK3PXP"
        vc.timeBasedSwitch.isOn = true
        vc.periodCounterField.text = "30"
        vc.editingChangedForTextField(vc.secretField)
        XCTAssertTrue(vc.doneItem.isEnabled)

        vc.didPressDone(vc.doneItem)
        XCTAssertFalse(
            vc.doneItem.isEnabled,
            "Done button must be disabled immediately on tap to prevent duplicate submissions"
        )
        vc.didPressDone(vc.doneItem)

        let deadline = Date().addingTimeInterval(1.0)
        while spy.createdAccounts.isEmpty, Date() < deadline {
            RunLoop.main.run(until: Date().addingTimeInterval(0.02))
        }
        RunLoop.main.run(until: Date().addingTimeInterval(0.15))

        XCTAssertEqual(
            spy.createdAccounts.count,
            1,
            "Double-tapping Done during dismissal must create at most one account"
        )
    }
}
