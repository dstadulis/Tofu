protocol AccountUpdateDelegate: AnyObject {
    @discardableResult
    func updateAccount(_ account: Account) -> Bool

    @discardableResult
    func incrementCounter(for account: Account) -> Bool
}
