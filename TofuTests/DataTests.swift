import XCTest
import ObjectiveC
@testable import Tofu

fileprivate extension NSURL {
    nonisolated(unsafe) static var tofuTestAllowSecurityScope = true
    nonisolated(unsafe) static var tofuTestStartCount = 0
    nonisolated(unsafe) static var tofuTestStopCount = 0

    @objc(tofu_test_startAccessingSecurityScopedResource)
    dynamic func tofu_test_startAccessingSecurityScopedResource() -> Bool {
        NSURL.tofuTestStartCount += 1
        return NSURL.tofuTestAllowSecurityScope
    }

    @objc(tofu_test_stopAccessingSecurityScopedResource)
    dynamic func tofu_test_stopAccessingSecurityScopedResource() {
        NSURL.tofuTestStopCount += 1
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
        let encryptedAccounts = try interop.encryptedData(for: sourceAccounts, with: "12345678")
        let decryptedAccounts = try interop.decryptAccounts(from: encryptedAccounts, with: "12345678")
        XCTAssertEqual(sourceAccounts, decryptedAccounts)
        XCTAssertThrowsError(try interop.decryptAccounts(from: encryptedAccounts, with: "87654321"))
    }

    func testSecurityScopedURLRejectsExplicitRequestWhenOnlyInherited() throws {
        let startOrig = try XCTUnwrap(class_getInstanceMethod(NSURL.self, #selector(NSURL.startAccessingSecurityScopedResource)))
        let startSwiz = try XCTUnwrap(class_getInstanceMethod(NSURL.self, #selector(NSURL.tofu_test_startAccessingSecurityScopedResource)))
        let stopOrig = try XCTUnwrap(class_getInstanceMethod(NSURL.self, #selector(NSURL.stopAccessingSecurityScopedResource)))
        let stopSwiz = try XCTUnwrap(class_getInstanceMethod(NSURL.self, #selector(NSURL.tofu_test_stopAccessingSecurityScopedResource)))

        NSURL.tofuTestAllowSecurityScope = false
        NSURL.tofuTestStartCount = 0
        NSURL.tofuTestStopCount = 0
        method_exchangeImplementations(startOrig, startSwiz)
        method_exchangeImplementations(stopOrig, stopSwiz)
        defer {
            method_exchangeImplementations(startOrig, startSwiz)
            method_exchangeImplementations(stopOrig, stopSwiz)
            NSURL.tofuTestAllowSecurityScope = true
        }

        let tempDir = FileManager.default.temporaryDirectory
        let fileURL = tempDir.appendingPathComponent("tofu-vuln14-\(UUID().uuidString).tmp")
        try Data("test".utf8).write(to: fileURL)
        defer { try? FileManager.default.removeItem(at: fileURL) }

        do {
            let inherited = SecurityScopedURL(inheritingExistingScopeOf: fileURL)
            // 1. Explicitly requesting access while only an inherited handle is cached must NOT bypass .fail
            XCTAssertThrowsError(try SecurityScopedURL(explicitlyRequestingAccessTo: fileURL)) { error in
                guard case SecurityScopedURLError.accessDenied = error else {
                    XCTFail("Expected SecurityScopedURLError.accessDenied, got \(error)")
                    return
                }
            }
            _ = inherited.url
        }

        // 2. Releasing an inherited-only handle must NEVER call stopAccessingSecurityScopedResource()
        XCTAssertEqual(NSURL.tofuTestStopCount, 0,
                       "Deallocating an inherited-only SecurityScopedURL must not emit an unbalanced stopAccessingSecurityScopedResource()")
    }

    func testSecurityScopedURLHashMatchesEquality() throws {
        let tempDir = FileManager.default.temporaryDirectory
        let fileURL = tempDir.appendingPathComponent("tofu-vuln14-hash-\(UUID().uuidString).tmp")
        let symlinkURL = tempDir.appendingPathComponent("tofu-vuln14-hash-link-\(UUID().uuidString).tmp")
        try Data("test".utf8).write(to: fileURL)
        try FileManager.default.createSymbolicLink(at: symlinkURL, withDestinationURL: fileURL)
        defer {
            try? FileManager.default.removeItem(at: symlinkURL)
            try? FileManager.default.removeItem(at: fileURL)
        }

        let s1 = SecurityScopedURL(inheritingExistingScopeOf: fileURL)
        let s2 = SecurityScopedURL(inheritingExistingScopeOf: fileURL)
        let s3 = SecurityScopedURL(inheritingExistingScopeOf: symlinkURL)

        XCTAssertTrue(s1.isEqual(s2))
        XCTAssertEqual(s1.hash, s2.hash)
        XCTAssertEqual(Set([s1, s2]).count, 1)

        XCTAssertTrue(s1.isEqual(s3))
        XCTAssertEqual(s1.hash, s3.hash)
        XCTAssertEqual(Set([s1, s3]).count, 1)
    }
}
