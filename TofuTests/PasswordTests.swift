import UIKit
import XCTest
@testable import Tofu

class PasswordTests: XCTestCase {
    func testValueForDate() {
        let secret = "12345678901234567890".data(using: String.Encoding.ascii)!
        let counterBasedTests: [(Int, String, String, String)] = [
            (0, "755224", "875740", "125165"),
            (1, "287082", "247374", "342147"),
            (2, "359152", "254785", "730102"),
            (3, "969429", "496144", "778726"),
            (4, "338314", "480556", "937510"),
            (5, "254676", "697997", "848329"),
            (6, "287922", "191609", "266680"),
            (7, "162583", "579288", "588359"),
            (8, "399871", "895912", "039399"),
            (9, "520489", "184989", "643409"),
            ]
        let timeBasedTests = [
            (Date(timeIntervalSince1970: 59), "94287082", "32247374", "69342147"),
            (Date(timeIntervalSince1970: 1111111109), "07081804", "34756375", "63049338"),
            (Date(timeIntervalSince1970: 1111111111), "14050471", "74584430", "54380122"),
            (Date(timeIntervalSince1970: 1234567890), "89005924", "42829826", "76671578"),
            (Date(timeIntervalSince1970: 2000000000), "69279037", "78428693", "56464532"),
            (Date(timeIntervalSince1970: 20000000000), "65353130", "24142410", "69481994"),
            ]
        let counterBasedSHA1Password = passwordWithSecret(secret, algorithm: .sha1, digits: 6,
                                                          timeBased: false)
        let counterBasedSHA256Password = passwordWithSecret(secret, algorithm: .sha256, digits: 6,
                                                            timeBased: false)
        let counterBasedSHA512Password = passwordWithSecret(secret, algorithm: .sha512, digits: 6,
                                                            timeBased: false)
        let timeBasedSHA1Password = passwordWithSecret(secret, algorithm: .sha1, digits: 8,
                                                       timeBased: true)
        let timeBasedSHA256Password = passwordWithSecret(secret, algorithm: .sha256, digits: 8,
                                                         timeBased: true)
        let timeBasedSHA512Password = passwordWithSecret(secret, algorithm: .sha512, digits: 8,
                                                         timeBased: true)
        
        for (counter, expSHA1, expSHA256, expSHA512) in counterBasedTests {
            counterBasedSHA1Password.counter = counter
            XCTAssertEqual(counterBasedSHA1Password.valueForDate(Date()), expSHA1)
            counterBasedSHA256Password.counter = counter
            XCTAssertEqual(counterBasedSHA256Password.valueForDate(Date()), expSHA256)
            counterBasedSHA512Password.counter = counter
            XCTAssertEqual(counterBasedSHA512Password.valueForDate(Date()), expSHA512)
        }
        
        for (date, expSHA1, expSHA256, expSHA512) in timeBasedTests {
            XCTAssertEqual(timeBasedSHA1Password.valueForDate(date), expSHA1)
            XCTAssertEqual(timeBasedSHA256Password.valueForDate(date), expSHA256)
            XCTAssertEqual(timeBasedSHA512Password.valueForDate(date), expSHA512)
        }
    }
    
    func testProgressForDate() {
        let password = Password()
        password.period = 30
        
        XCTAssertEqual(password.progressForDate(Date(timeIntervalSince1970: 0)), 1)
        XCTAssertEqual(password.progressForDate(Date(timeIntervalSince1970: 15)), 0.5)
        XCTAssertEqual(password.progressForDate(Date(timeIntervalSince1970: 22.5)), 0.25)
        XCTAssertEqual(password.progressForDate(Date(timeIntervalSince1970: 30)), 1)
    }
    
    func timeIntervalRemainingForDate() {
        let password = Password()
        password.period = 30
        
        XCTAssertEqual(password.timeIntervalRemainingForDate(Date(timeIntervalSince1970: 0)), 30)
        XCTAssertEqual(password.timeIntervalRemainingForDate(Date(timeIntervalSince1970: 15)), 15)
        XCTAssertEqual(password.timeIntervalRemainingForDate(Date(timeIntervalSince1970: 22.5)), 7.5)
        XCTAssertEqual(password.timeIntervalRemainingForDate(Date(timeIntervalSince1970: 30)), 0)
    }
    
    @MainActor
    func testHOTPButtonDoesNotDesyncInMemoryCounterWhenKeychainUpdateFails() throws {
        let secret = "12345678901234567890".data(using: .ascii)!
        let storyboard = UIStoryboard(name: "Main", bundle: Bundle(for: AccountsViewController.self))

        // Failure path: Keychain update returns false (e.g. locked device or missing persistentRef).
        // In-memory counter must remain at 5 and a subsequent timer tick must not render counter=6 ("287 922").
        let navForFailure = try XCTUnwrap(storyboard.instantiateInitialViewController() as? UINavigationController)
        let accountsVCForFailure = try XCTUnwrap(navForFailure.viewControllers.first as? AccountsViewController)
        accountsVCForFailure.loadViewIfNeeded()

        let failingAccount = Account()
        failingAccount.name = "alice@example.com"
        failingAccount.issuer = "Example"
        failingAccount.persistentRef = Data("nonexistent-keychain-ref".utf8)
        failingAccount.password = passwordWithSecret(secret, algorithm: .sha1, digits: 6, timeBased: false)
        failingAccount.password.counter = 5

        let failingCell = try XCTUnwrap(
            accountsVCForFailure.tableView.dequeueReusableCell(withIdentifier: "AccountCell") as? AccountCell
        )
        failingCell.account = failingAccount
        failingCell.delegate = accountsVCForFailure
        XCTAssertEqual(failingCell.valueLabel.text, "254 676")

        failingCell.didPressButton(UIButton())
        failingCell.updateWithDate(Date())

        XCTAssertEqual(
            failingAccount.password.counter,
            5,
            "In-memory HOTP counter must not advance when Keychain persistence fails"
        )
        XCTAssertEqual(
            failingCell.valueLabel.text,
            "254 676",
            "Timer redraw must not display an unpersisted HOTP code after Keychain update failure"
        )

        // Success path: When Keychain update succeeds, both in-memory counter and persisted Keychain counter advance to 6.
        let keychain = Keychain()
        let persistedAccount = Account()
        persistedAccount.name = "hotp-verify-\(UUID().uuidString)@example.com"
        persistedAccount.issuer = "Example"
        persistedAccount.password = passwordWithSecret(secret, algorithm: .sha1, digits: 6, timeBased: false)
        persistedAccount.password.counter = 5

        XCTAssertTrue(keychain.insertAccount(persistedAccount))
        defer { _ = keychain.deleteAccount(persistedAccount) }

        let persistedRef = try XCTUnwrap(persistedAccount.persistentRef)
        let navForSuccess = try XCTUnwrap(storyboard.instantiateInitialViewController() as? UINavigationController)
        let accountsVCForSuccess = try XCTUnwrap(navForSuccess.viewControllers.first as? AccountsViewController)
        accountsVCForSuccess.view.frame = CGRect(x: 0, y: 0, width: 390, height: 844)
        accountsVCForSuccess.loadViewIfNeeded()
        accountsVCForSuccess.tableView.layoutIfNeeded()

        let rowCount = accountsVCForSuccess.tableView.numberOfRows(inSection: 0)
        var targetIndexPath: IndexPath?
        for row in 0..<rowCount {
            let indexPath = IndexPath(row: row, section: 0)
            accountsVCForSuccess.tableView.scrollToRow(at: indexPath, at: .top, animated: false)
            accountsVCForSuccess.tableView.layoutIfNeeded()
            if let cell = accountsVCForSuccess.tableView.cellForRow(at: indexPath) as? AccountCell,
               cell.account.persistentRef == persistedRef {
                targetIndexPath = indexPath
                break
            }
        }
        let foundIndexPath = try XCTUnwrap(targetIndexPath)
        let successCell = try XCTUnwrap(accountsVCForSuccess.tableView.cellForRow(at: foundIndexPath) as? AccountCell)
        XCTAssertEqual(successCell.valueLabel.text, "254 676")

        successCell.didPressButton(UIButton())

        XCTAssertEqual(successCell.account.password.counter, 6)
        XCTAssertEqual(successCell.valueLabel.text, "287 922")
        let reloaded = keychain.accounts.first { $0.persistentRef == persistedRef }
        XCTAssertEqual(reloaded?.password.counter, 6)
    }

    @MainActor
    func testSearchResultsHOTPUpdateDoesNotDisplayUnpersistedCodeOnKeychainFailure() throws {
        let secret = "12345678901234567890".data(using: .ascii)!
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
        let searchController = try XCTUnwrap(accountsVC.navigationItem.searchController)
        let searchResultsVC = try XCTUnwrap(
            searchController.searchResultsController as? AccountSearchResultsViewController
        )
        defer {
            searchController.presentedViewController?.dismiss(animated: false)
            nav.presentedViewController?.dismiss(animated: false)
            searchResultsVC.accounts = []
            searchController.isActive = false
            window.isHidden = true
            window.rootViewController = nil
            previousKeyWindow?.makeKeyAndVisible()
        }

        let failingAccount = Account()
        failingAccount.name = "search-hotp@example.com"
        failingAccount.issuer = "Example"
        failingAccount.persistentRef = Data("nonexistent-search-keychain-ref".utf8)
        failingAccount.password = passwordWithSecret(secret, algorithm: .sha1, digits: 6, timeBased: false)
        failingAccount.password.counter = 5

        searchResultsVC.loadViewIfNeeded()
        searchResultsVC.accounts = []
        searchController.showsSearchResultsController = true
        searchController.isActive = true
        let activationDeadline = Date().addingTimeInterval(1.0)
        while (accountsVC.presentedViewController !== searchController || searchController.transitionCoordinator != nil),
              Date() < activationDeadline {
            RunLoop.main.run(until: Date().addingTimeInterval(0.02))
        }

        XCTAssertTrue(accountsVC.presentedViewController === searchController)
        searchResultsVC.accounts = [failingAccount]
        searchResultsVC.tableView.layoutIfNeeded()

        let cell = try XCTUnwrap(
            searchResultsVC.tableView.cellForRow(at: IndexPath(row: 0, section: 0)) as? AccountCell
        )
        XCTAssertEqual(cell.valueLabel.text, "254 676")

        cell.didPressButton(UIButton())
        func presentedAlert(from root: UIViewController) -> UIAlertController? {
            if let alert = root as? UIAlertController { return alert }
            if let presented = root.presentedViewController, let alert = presentedAlert(from: presented) {
                return alert
            }
            for child in root.children {
                if let alert = presentedAlert(from: child) { return alert }
            }
            return nil
        }
        let alertDeadline = Date().addingTimeInterval(1.0)
        while presentedAlert(from: nav) == nil, Date() < alertDeadline {
            RunLoop.main.run(until: Date().addingTimeInterval(0.02))
        }
        AccountsTableViewUpdater(tableView: searchResultsVC.tableView).updateCells()

        XCTAssertEqual(
            failingAccount.password.counter,
            5,
            "In-memory HOTP counter must remain 5 when Keychain persistence fails from search results"
        )
        XCTAssertEqual(
            cell.valueLabel.text,
            "254 676",
            "Search results cell must not render unpersisted counter=6 OTP when Keychain persistence fails"
        )
        let alert = presentedAlert(from: nav)
        XCTAssertNotNil(
            alert,
            "Keychain update failure alert must be presented on active search UI rather than silently dropped"
        )
        XCTAssertEqual(alert?.title, "Could Not Update Account")
    }

    private func passwordWithSecret(_ secret: Data, algorithm: Algorithm, digits: Int,
                                        timeBased: Bool) -> Password {
        let password = Password()
        password.secret = secret
        password.algorithm = algorithm
        password.digits = digits
        password.timeBased = timeBased
        return password
    }
}
