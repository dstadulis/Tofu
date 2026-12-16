import UIKit

class AccountCreationViewController: UITableViewController, AlgorithmSelectionDelegate {
    @IBOutlet weak var doneItem: UIBarButtonItem!
    @IBOutlet weak var nameField: UITextField!
    @IBOutlet weak var issuerField: UITextField!
    @IBOutlet weak var secretField: UITextField!
    @IBOutlet weak var algorithmLabel: UILabel!
    @IBOutlet weak var eightDigitsSwitch: UISwitch!
    @IBOutlet weak var timeBasedSwitch: UISwitch!
    @IBOutlet weak var periodCounterCell: UITableViewCell!
    @IBOutlet weak var periodCounterLabel: UILabel!
    @IBOutlet weak var periodCounterField: UITextField!
    var delegate: AccountCreationDelegate?
    private var algorithm = Algorithm.sha1
    private var periodString: String?
    private var counterString: String?
    private var isSubmitting = false

    private static func parseStrictInteger(_ text: String, in range: ClosedRange<Int>) -> Int? {
        guard !text.isEmpty,
              text.allSatisfy({ $0.isASCII && $0.isNumber }),
              let value = Int(text),
              range.contains(value) else {
            return nil
        }
        return value
    }

    private var decodedSecret: Data? {
        guard let text = secretField.text, !text.isEmpty,
              let data = Data(base32Encoded: text), !data.isEmpty else {
            return nil
        }
        return data
    }

    private var period: Int? {
        guard let text = periodCounterField.text, !text.isEmpty else { return 30 }
        return Self.parseStrictInteger(text, in: 1...86_400)
    }

    private var counter: Int? {
        guard let text = periodCounterField.text, !text.isEmpty else { return 0 }
        return Self.parseStrictInteger(text, in: 0...Int(Int32.max))
    }

    @IBAction func didPressCancel(_ sender: UIBarButtonItem) {
        presentingViewController?.dismiss(animated: true, completion: nil)
    }

    @IBAction func didPressDone(_ sender: UIBarButtonItem) {
        guard !isSubmitting, let secret = decodedSecret else {
            validate()
            return
        }

        let password = Password()
        password.timeBased = timeBasedSwitch.isOn
        password.algorithm = algorithm
        password.digits = eightDigitsSwitch.isOn ? 8 : 6
        password.secret = secret

        if timeBasedSwitch.isOn {
            guard let validPeriod = period else {
                validate()
                return
            }
            password.period = validPeriod
        } else {
            guard let validCounter = counter else {
                validate()
                return
            }
            password.counter = validCounter
        }

        isSubmitting = true
        doneItem.isEnabled = false

        let account = Account()
        account.name = nameField.text
        account.issuer = issuerField.text
        account.password = password

        let delegate = self.delegate
        presentingViewController?.dismiss(animated: true) {
            delegate?.createAccount(account)
        }
    }

    @IBAction func editingChangedForTextField(_ textField: UITextField) {
        validate()
    }

    @IBAction func valueChangedForTimeBasedSwitch() {
        if self.timeBasedSwitch.isOn {
            counterString = periodCounterField.text
        } else {
            periodString = periodCounterField.text
        }
        UIView.transition(with: periodCounterCell,
                          duration: 0.2,
                          options: .transitionCrossDissolve,
                          animations: {
                            if self.timeBasedSwitch.isOn {
                                self.periodCounterLabel.text = "Period"
                                self.periodCounterField.placeholder = String(30)
                                self.periodCounterField.text = self.periodString
                            } else {
                                self.periodCounterLabel.text = "Counter"
                                self.periodCounterField.placeholder = String(0)
                                self.periodCounterField.text = self.counterString
                            }
        }, completion: nil)
        validate()
    }

    override func viewDidLoad() {
        super.viewDidLoad()
        nameField.becomeFirstResponder()
        algorithmLabel.text = algorithm.name
        validate()
    }

    override func prepare(for segue: UIStoryboardSegue, sender: Any?) {
        if let algorithmsController = segue.destination as? AlgorithmsViewController {
            algorithmsController.algorithms = [.sha1, .sha256, .sha512]
            algorithmsController.selected = algorithm
            algorithmsController.delegate = self
        }
    }

    private func validate() {
        doneItem.isEnabled = !isSubmitting &&
            decodedSecret != nil &&
            (timeBasedSwitch.isOn ? period != nil : counter != nil)
    }

    // MARK: AlgorithmSelectionDelegate

    func selectAlgorithm(_ algorithm: Algorithm) {
        self.algorithm = algorithm
        algorithmLabel.text = algorithm.name
    }
}
