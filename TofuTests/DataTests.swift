import SwiftUI
import UIKit
import XCTest
@testable import Tofu

private final class VULN09TriggerBox {
    var trigger: ((MigrationImportStep.Action, MigrationImportStep.Context) -> Void)?
}

private struct VULN09FlowStep: FlowCoordinatorStep {
    static func == (lhs: VULN09FlowStep, rhs: VULN09FlowStep) -> Bool {
        lhs.id == rhs.id && lhs.representsDismissal == rhs.representsDismissal
    }

    static func nextStep(from stepId: MigrationImportStep.Id,
                         performing action: MigrationImportStep.Action,
                         with context: MigrationImportStep.Context) -> VULN09FlowStep {
        VULN09FlowStep(id: .dismiss, representsDismissal: true, view: { _ in AnyView(EmptyView()) })
    }

    let id: MigrationImportStep.Id
    let representsDismissal: Bool
    let view: (@escaping (MigrationImportStep.Action, MigrationImportStep.Context) -> Void) -> AnyView

    func hash(into hasher: inout Hasher) {
        hasher.combine(id)
        hasher.combine(representsDismissal)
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

    @MainActor
    func testFlowCoordinatorDoubleTapDoesNotInvokeCompletionTwiceOrOrphanKeychainItem() throws {
        let keychain = Keychain()
        let account = Account()
        account.name = "vuln09-\(UUID().uuidString)@example.com"
        account.issuer = "Example"
        account.password.secret = try XCTUnwrap(Data(base32Encoded: "JBSWY3DPEHPK3PXP"))
        account.password.timeBased = true
        account.password.period = 30
        account.password.digits = 6

        var insertedRefs: [Data] = []
        defer {
            for ref in insertedRefs {
                let cleanup = Account()
                cleanup.persistentRef = ref
                _ = keychain.deleteAccount(cleanup)
            }
        }

        let triggerBox = VULN09TriggerBox()
        let initialStep = VULN09FlowStep(id: .confirmImport, representsDismissal: false) { completion in
            triggerBox.trigger = completion
            return AnyView(Text("Confirm"))
        }

        var completionCount = 0
        let coordinator = FlowCoordinator<VULN09FlowStep>(initialStep: initialStep) { _, action, context in
            completionCount += 1
            if action == .confirm {
                for imported in context.accountsToImport {
                    if keychain.insertAccount(imported), let ref = imported.persistentRef {
                        insertedRefs.append(ref)
                    }
                }
            }
        }

        let windowScene = try XCTUnwrap(
            UIApplication.shared.connectedScenes.compactMap { $0 as? UIWindowScene }.first
        )
        let previousKeyWindow = windowScene.windows.first { $0.isKeyWindow }
        let window = UIWindow(windowScene: windowScene)
        window.frame = CGRect(x: 0, y: 0, width: 390, height: 844)
        let host = UIHostingController(rootView: coordinator)
        window.rootViewController = host
        window.makeKeyAndVisible()
        window.layoutIfNeeded()
        defer {
            window.isHidden = true
            window.rootViewController = nil
            previousKeyWindow?.makeKeyAndVisible()
        }

        let deadline = Date().addingTimeInterval(1.0)
        while triggerBox.trigger == nil, Date() < deadline {
            RunLoop.main.run(until: Date().addingTimeInterval(0.02))
        }
        let trigger = try XCTUnwrap(triggerBox.trigger)
        let context = MigrationImportStep.Context(
            existingAccounts: [],
            encryptedImportAccounts: Data(),
            decryptedImportAccounts: [account],
            accountsToImport: [account]
        )

        // Simulate rapid double-tap during dismissal animation.
        trigger(.confirm, context)
        trigger(.confirm, context)
        trigger(.cancel, context)

        XCTAssertEqual(
            completionCount,
            1,
            "FlowCoordinator must execute completionHandler at most once on re-entrant dismissal actions"
        )
        XCTAssertEqual(
            insertedRefs.count,
            1,
            "Re-entrant double-tap must not insert duplicate Keychain items or overwrite persistentRef"
        )
    }
}
