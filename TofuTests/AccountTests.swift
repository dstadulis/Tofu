import XCTest
@testable import Tofu

@objc(VULN05CounterArchivePayload)
private final class VULN05CounterArchivePayload: NSObject, NSSecureCoding {
    static var supportsSecureCoding: Bool { true }
    let counter64: Int64?
    let counter32: Int32?
    let period64: Int64
    let secret: Data

    init(counter64: Int64? = nil, counter32: Int32? = nil, period64: Int64 = 30, secret: Data) {
        self.counter64 = counter64
        self.counter32 = counter32
        self.period64 = period64
        self.secret = secret
    }

    required init?(coder: NSCoder) { nil }

    func encode(with coder: NSCoder) {
        coder.encode(false, forKey: "timeBased")
        coder.encode(Algorithm.sha1.rawValue, forKey: "algorithm")
        coder.encode(Int32(6), forKey: "digits")
        coder.encode(secret, forKey: "secret")
        if let counter64 {
            coder.encode(counter64, forKey: "counter")
        } else if let counter32 {
            coder.encode(counter32, forKey: "counter")
        }
        coder.encode(period64, forKey: "period")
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

    func testInitWithURLRejectsOutOfRangePeriodAndInvalidCounter() {
        let int32OverflowPeriod = URL(
            string: "otpauth://totp/Example:alice@example.com?secret=JBSWY3DPEHPK3PXP&period=2147483648"
        )!
        XCTAssertNil(
            Account(url: int32OverflowPeriod),
            "TOTP period exceeding Int32.max must be rejected before Account.encode traps"
        )

        let excessivePeriod = URL(
            string: "otpauth://totp/Example:alice@example.com?secret=JBSWY3DPEHPK3PXP&period=999999"
        )!
        XCTAssertNil(
            Account(url: excessivePeriod),
            "TOTP period exceeding 86400 seconds must be rejected"
        )

        let overflowCounter = URL(
            string: "otpauth://hotp/Example:alice@example.com?secret=JBSWY3DPEHPK3PXP&counter=99999999999999999999"
        )!
        XCTAssertNil(
            Account(url: overflowCounter),
            "Unparseable/overflowing HOTP counter must be rejected instead of silently defaulting to 0"
        )

        let negativeCounter = URL(
            string: "otpauth://hotp/Example:alice@example.com?secret=JBSWY3DPEHPK3PXP&counter=-1"
        )!
        XCTAssertNil(
            Account(url: negativeCounter),
            "Negative HOTP counter must be rejected"
        )
    }

    func testSecureCodingPreserves64BitHOTPCounterAndRejectsInvalidPeriod() throws {
        let secret = try XCTUnwrap(Data(base32Encoded: "JBSWY3DPEHPK3PXP"))

        // Out-of-range period (> 86400) in archive must be rejected.
        let badPeriodArchiver = NSKeyedArchiver(requiringSecureCoding: true)
        badPeriodArchiver.setClassName("Account", for: VULN05CounterArchivePayload.self)
        badPeriodArchiver.encode(VULN05CounterArchivePayload(counter32: 0, period64: 999_999, secret: secret),
                                 forKey: NSKeyedArchiveRootObjectKey)
        badPeriodArchiver.finishEncoding()
        let decodedBadPeriod = try? NSKeyedUnarchiver.unarchivedObject(ofClass: Account.self, from: badPeriodArchiver.encodedData)
        XCTAssertNil(decodedBadPeriod, "Account.init?(coder:) must reject out-of-range TOTP periods")

        // Legacy Int32-encoded accounts must continue decoding identically.
        let archiver32 = NSKeyedArchiver(requiringSecureCoding: true)
        archiver32.setClassName("Account", for: VULN05CounterArchivePayload.self)
        archiver32.encode(VULN05CounterArchivePayload(counter32: 42, secret: secret),
                          forKey: NSKeyedArchiveRootObjectKey)
        archiver32.finishEncoding()
        let decoded32 = try NSKeyedUnarchiver.unarchivedObject(ofClass: Account.self, from: archiver32.encodedData)
        XCTAssertEqual(decoded32?.password.counter, 42)

        // Once 64-bit counter/period coding is enforced, verify Int64 counter > Int32.max round-trips without truncation or trap.
        guard decodedBadPeriod == nil else { return }

        let highCounter: Int64 = 5_000_000_000 // > Int32.max (RFC 4226 64-bit counter)
        let archiver64 = NSKeyedArchiver(requiringSecureCoding: true)
        archiver64.setClassName("Account", for: VULN05CounterArchivePayload.self)
        archiver64.encode(VULN05CounterArchivePayload(counter64: highCounter, secret: secret),
                          forKey: NSKeyedArchiveRootObjectKey)
        archiver64.finishEncoding()

        let decoded64 = try NSKeyedUnarchiver.unarchivedObject(ofClass: Account.self, from: archiver64.encodedData)
        XCTAssertEqual(
            decoded64?.password.counter,
            Int(highCounter),
            "Account decoding must preserve 64-bit HOTP counters above Int32.max without truncation"
        )
        let validAccount = try XCTUnwrap(decoded64)
        let reencoded = try NSKeyedArchiver.archivedData(withRootObject: validAccount, requiringSecureCoding: true)
        let roundTripped = try NSKeyedUnarchiver.unarchivedObject(ofClass: Account.self, from: reencoded)
        XCTAssertEqual(roundTripped?.password.counter, Int(highCounter))
    }
}
