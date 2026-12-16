import XCTest
import SwiftUI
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
    func testAppDelegateDisallowsThirdPartyKeyboardExtension() {
        let delegate: UIApplicationDelegate = AppDelegate()
        let allowsKeyboard = delegate.application?(
            UIApplication.shared,
            shouldAllowExtensionPointIdentifier: .keyboard
        ) ?? true
        XCTAssertFalse(allowsKeyboard, "AppDelegate must disallow third-party keyboard extensions")

        let shareExtension = UIApplication.ExtensionPointIdentifier(rawValue: "com.apple.share-services")
        let allowsOther = delegate.application?(
            UIApplication.shared,
            shouldAllowExtensionPointIdentifier: shareExtension
        )
        XCTAssertEqual(allowsOther, true, "AppDelegate must allow non-keyboard extension points")
    }

    @MainActor
    func testSceneDelegateInstallsAndRemovesPrivacyCover() throws {
        let windowScene = try XCTUnwrap(UIApplication.shared.connectedScenes.first as? UIWindowScene)
        let window = UIWindow(windowScene: windowScene)
        if window.bounds.isEmpty {
            window.frame = CGRect(x: 0, y: 0, width: 390, height: 844)
        }
        window.rootViewController = UIViewController()
        window.layoutIfNeeded()

        let sceneDelegate = SceneDelegate()
        sceneDelegate.window = window
        let baselineSubviewCount = window.subviews.count

        sceneDelegate.sceneWillResignActive(windowScene)
        XCTAssertEqual(window.subviews.count, baselineSubviewCount + 1, "sceneWillResignActive must add a privacy cover")

        let coverView = try XCTUnwrap(window.subviews.last)
        XCTAssertEqual(coverView.frame, window.bounds)
        XCTAssertFalse(coverView.isHidden)
        XCTAssertGreaterThan(coverView.alpha, 0)

        sceneDelegate.sceneWillResignActive(windowScene)
        XCTAssertEqual(window.subviews.count, baselineSubviewCount + 1, "Privacy cover installation must be idempotent")

        sceneDelegate.sceneDidBecomeActive(windowScene)
        XCTAssertEqual(window.subviews.count, baselineSubviewCount, "sceneDidBecomeActive must remove the privacy cover")
        XCTAssertNil(coverView.superview)
    }

    @MainActor
    func testPasscodeViewUsesSecureTextField() throws {
        let windowScene = try XCTUnwrap(UIApplication.shared.connectedScenes.first as? UIWindowScene)
        let previousKeyWindow = windowScene.keyWindow
        let window = UIWindow(windowScene: windowScene)
        if window.bounds.isEmpty {
            window.frame = CGRect(x: 0, y: 0, width: 390, height: 844)
        }
        let host = UIHostingController(rootView: PasscodeView(digitCount: 6, passcode: .constant("")))
        window.rootViewController = host
        window.makeKeyAndVisible()
        defer {
            window.isHidden = true
            window.rootViewController = nil
            previousKeyWindow?.makeKeyAndVisible()
        }

        host.view.setNeedsLayout()
        host.view.layoutIfNeeded()
        CATransaction.flush()

        let renderPass = expectation(description: "SwiftUI layout pass")
        DispatchQueue.main.async { renderPass.fulfill() }
        wait(for: [renderPass], timeout: 1.0)
        host.view.layoutIfNeeded()

        func findTextField(in view: UIView) -> UITextField? {
            if let textField = view as? UITextField { return textField }
            for subview in view.subviews {
                if let found = findTextField(in: subview) { return found }
            }
            return nil
        }

        let textField = try XCTUnwrap(findTextField(in: host.view), "Expected PasscodeView to host a UITextField")
        XCTAssertTrue(textField.isSecureTextEntry, "PasscodeView must back input with SecureField")
        XCTAssertEqual(textField.autocorrectionType, .no, "PasscodeView must disable autocorrection")
    }
}
