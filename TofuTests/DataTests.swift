import XCTest
import UIKit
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

private final class DummyAccountCreationDelegate: AccountCreationDelegate {
    func createAccount(_ account: Account) {}
    func createAccounts(_ accounts: [Account]) {}
}

extension DataTests {
    private func appInboxDirectory() throws -> URL {
        let documents = try FileManager.default.url(for: .documentDirectory,
                                                    in: .userDomainMask,
                                                    appropriateFor: nil,
                                                    create: true)
        let inbox = documents.appendingPathComponent("Inbox", isDirectory: true)
        try FileManager.default.createDirectory(at: inbox, withIntermediateDirectories: true)
        return inbox
    }

    func testIsInAppInboxRejectsNonFileURLsAndExternalSymlinks() throws {
        let fm = FileManager.default
        let inbox = try appInboxDirectory()

        let genuineInboxFile = inbox.appendingPathComponent("vuln20-\(UUID().uuidString).tofumigration")
        try Data("test".utf8).write(to: genuineInboxFile)
        defer { try? fm.removeItem(at: genuineInboxFile) }

        let externalSymlink = fm.temporaryDirectory
            .appendingPathComponent("vuln20-symlink-\(UUID().uuidString).tofumigration")
        try fm.createSymbolicLink(at: externalSymlink, withDestinationURL: genuineInboxFile)
        defer { try? fm.removeItem(at: externalSymlink) }

        let plainHTTPS = try XCTUnwrap(URL(string: "https://example.com/archive.tofumigration"))
        var craftedComponents = URLComponents()
        craftedComponents.scheme = "https"
        craftedComponents.host = "example.com"
        craftedComponents.path = genuineInboxFile.standardizedFileURL.resolvingSymlinksInPath().path
        let craftedHTTPS = try XCTUnwrap(craftedComponents.url)

        XCTAssertTrue(genuineInboxFile.isInAppInbox, "Genuine file inside Documents/Inbox must return true")
        XCTAssertFalse(plainHTTPS.isInAppInbox, "Non-file URL must return false")
        XCTAssertFalse(craftedHTTPS.isInAppInbox, "Non-file URL with Inbox-matching path must return false")
        XCTAssertFalse(externalSymlink.isInAppInbox, "External symlink pointing into Documents/Inbox must return false")
    }

    @MainActor
    func testHandleOpeningOfInvalidInboxMigrationArchiveDeletesFile() throws {
        let fm = FileManager.default
        let inbox = try appInboxDirectory()
        let delegate = DummyAccountCreationDelegate()
        let sceneDelegate = SceneDelegate()

        // 1. Invalid archive inside Documents/Inbox must be removed
        let invalidInboxFile = inbox.appendingPathComponent("vuln04-invalid-\(UUID().uuidString).tofumigration")
        try Data("not-a-valid-migration-archive".utf8).write(to: invalidInboxFile)
        defer { try? fm.removeItem(at: invalidInboxFile) }

        sceneDelegate.handleOpeningOfMigrationArchive(at: invalidInboxFile,
                                                      accountDestination: delegate,
                                                      presentingIn: UIViewController())
        XCTAssertFalse(fm.fileExists(atPath: invalidInboxFile.path),
                       "Invalid .tofumigration file in Documents/Inbox must be deleted instead of stranded")

        // 2. Invalid archive outside Documents/Inbox must NOT be deleted
        let externalInvalidFile = fm.temporaryDirectory
            .appendingPathComponent("vuln04-external-\(UUID().uuidString).tofumigration")
        try Data("not-a-valid-migration-archive".utf8).write(to: externalInvalidFile)
        defer { try? fm.removeItem(at: externalInvalidFile) }

        sceneDelegate.handleOpeningOfMigrationArchive(at: externalInvalidFile,
                                                      accountDestination: delegate,
                                                      presentingIn: UIViewController())
        XCTAssertTrue(fm.fileExists(atPath: externalInvalidFile.path),
                      "Files outside Documents/Inbox must never be deleted")

        // 3. External symlink targeting an invalid file in Documents/Inbox must NOT be deleted
        let targetInboxFile = inbox.appendingPathComponent("vuln20-target-\(UUID().uuidString).tofumigration")
        try Data("not-a-valid-migration-archive".utf8).write(to: targetInboxFile)
        defer { try? fm.removeItem(at: targetInboxFile) }

        let externalSymlink = fm.temporaryDirectory
            .appendingPathComponent("vuln20-link-\(UUID().uuidString).tofumigration")
        try fm.createSymbolicLink(at: externalSymlink, withDestinationURL: targetInboxFile)
        defer { try? fm.removeItem(at: externalSymlink) }

        sceneDelegate.handleOpeningOfMigrationArchive(at: externalSymlink,
                                                      accountDestination: delegate,
                                                      presentingIn: UIViewController())
        XCTAssertNoThrow(try fm.attributesOfItem(atPath: externalSymlink.path),
                         "External symlink outside Documents/Inbox must not be deleted")
        XCTAssertTrue(fm.fileExists(atPath: targetInboxFile.path),
                      "Inbox target referenced via external symlink must not be deleted")
    }
}
