import UIKit
import XCTest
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

    func testInitWithURLHardensOtpauthParserAgainstDifferentialsAndSpoofing() {
        // Non-otpauth scheme must be rejected.
        XCTAssertNil(
            Account(url: URL(string: "https://totp/Example:alice@example.com?secret=JBSWY3DPEHPK3PXP")!),
            "Non-otpauth scheme must be rejected"
        )

        // Sticky duplicate algorithm parameter must be rejected instead of keeping first/last ambiguously.
        XCTAssertNil(
            Account(url: URL(string: "otpauth://totp/alice@example.com?secret=JBSWY3DPEHPK3PXP&algorithm=SHA256&algorithm=SHA1")!),
            "Duplicate algorithm query parameters must be rejected"
        )

        // Duplicate secret parameter must be rejected.
        XCTAssertNil(
            Account(url: URL(string: "otpauth://totp/alice@example.com?secret=JBSWY3DPEHPK3PXP&secret=MZXW6YTBOI")!),
            "Duplicate secret query parameters must be rejected"
        )

        // Unknown algorithms must not silently downgrade to SHA1.
        XCTAssertNil(
            Account(url: URL(string: "otpauth://totp/alice@example.com?secret=JBSWY3DPEHPK3PXP&algorithm=MD5")!),
            "Unknown algorithm MD5 must not silently downgrade to SHA1"
        )
        XCTAssertNil(
            Account(url: URL(string: "otpauth://totp/alice@example.com?secret=JBSWY3DPEHPK3PXP&algorithm=SHA3-256")!),
            "Unknown algorithm SHA3-256 must not silently downgrade to SHA1"
        )

        // Case-insensitive host and algorithm must be respected (not downgraded to SHA1).
        let caseInsensitive = Account(
            url: URL(string: "otpauth://TOTP/alice@example.com?secret=JBSWY3DPEHPK3PXP&algorithm=sha256")!
        )
        XCTAssertNotNil(caseInsensitive, "Uppercase TOTP host should be accepted per RFC 3986")
        XCTAssertEqual(caseInsensitive?.password.algorithm, .sha256, "Lowercase sha256 must not downgrade to SHA1")

        // Malformed numeric query parameters must fail instead of silently falling back to defaults.
        XCTAssertNil(
            Account(url: URL(string: "otpauth://totp/alice@example.com?secret=JBSWY3DPEHPK3PXP&digits=abc")!),
            "Malformed digits must be rejected"
        )
        XCTAssertNil(
            Account(url: URL(string: "otpauth://totp/alice@example.com?secret=JBSWY3DPEHPK3PXP&period=abc")!),
            "Malformed period must be rejected"
        )
        XCTAssertNil(
            Account(url: URL(string: "otpauth://hotp/alice@example.com?secret=JBSWY3DPEHPK3PXP&counter=abc")!),
            "Malformed counter must be rejected"
        )

        // Conflicting label issuer vs query issuer must be rejected to prevent brand spoofing.
        XCTAssertNil(
            Account(url: URL(string: "otpauth://totp/Attacker:alice@example.com?secret=JBSWY3DPEHPK3PXP&issuer=GitHub")!),
            "Conflicting label and query issuer must be rejected to prevent issuer spoofing"
        )

        // Multi-colon labels must split only on the first colon.
        let multiColon = Account(
            url: URL(string: "otpauth://totp/Example:team:alice@example.com?secret=JBSWY3DPEHPK3PXP")!
        )
        XCTAssertEqual(multiColon?.issuer, "Example")
        XCTAssertEqual(multiColon?.name, "team:alice@example.com")
    }

    @MainActor
    func testMailchimpIconMatcherRejectsLookalikeDomainSpoofing() throws {
        let storyboard = UIStoryboard(name: "Main", bundle: Bundle(for: AccountsViewController.self))
        let nav = try XCTUnwrap(storyboard.instantiateInitialViewController() as? UINavigationController)
        let accountsVC = try XCTUnwrap(nav.viewControllers.first as? AccountsViewController)
        accountsVC.loadViewIfNeeded()

        let cell = try XCTUnwrap(
            accountsVC.tableView.dequeueReusableCell(withIdentifier: "AccountCell") as? AccountCell
        )

        let spoofed = Account()
        spoofed.issuer = nil
        spoofed.name = "admin.mailchimp.com@attacker.example"
        spoofed.password.secret = try XCTUnwrap(Data(base32Encoded: "JBSWY3DPEHPK3PXP"))
        cell.account = spoofed
        XCTAssertNil(
            cell.accountImageView.image,
            "Lookalike email local-part containing admin.mailchimp.com must not render the Mailchimp brand icon"
        )

        let legitimate = Account()
        legitimate.issuer = nil
        legitimate.name = "user@us20.admin.mailchimp.com"
        legitimate.password.secret = try XCTUnwrap(Data(base32Encoded: "JBSWY3DPEHPK3PXP"))
        cell.account = legitimate
        XCTAssertNotNil(
            cell.accountImageView.image,
            "Legitimate Mailchimp host email must continue rendering the Mailchimp brand icon"
        )
    }
}
