import UIKit

class AccountsTableViewUpdater: NSObject {
    weak var tableView: UITableView?
    private var timer: Timer?
    
    init(tableView: UITableView) {
        self.tableView = tableView
    }

    deinit {
        stopUpdating()
    }
    
    func startUpdating() {
        stopUpdating()
        let timer = Timer(timeInterval: 1, repeats: true) { [weak self] timer in
            guard let self, self.tableView != nil else {
                timer.invalidate()
                return
            }
            self.updateCells()
        }
        self.timer = timer
        RunLoop.main.add(timer, forMode: RunLoop.Mode.common)
    }

    func stopUpdating() {
        timer?.invalidate()
        timer = nil
    }
    
    @objc func updateCells() {
        guard let tableView else {
            stopUpdating()
            return
        }
        let now = Date()
        for cell in tableView.visibleCells {
            guard let accountCell = cell as? AccountCell else { continue }
            accountCell.updateWithDate(now)
        }
    }
}
