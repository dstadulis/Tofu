import Foundation

@objc(Account) class Account: NSObject, NSSecureCoding {
    static var supportsSecureCoding: Bool { return true }

    /// This is a "pointer" to the account in the Keychain, and is set upon encode to/decode from such. It's not
    /// included in serialisation or equality checks, since it's not required for exporting to/importing from from
    /// elsewhere, and isn't useful for duplicate checking etc.
    var persistentRef: Data?
    var name: String?
    var issuer: String?
    var password = Password()

    override init() {}

    init?(url: URL) {
        guard url.scheme?.lowercased() == "otpauth" else { return nil }
        guard let host = url.host?.lowercased(), host == "hotp" || host == "totp" else { return nil }
        guard let components = URLComponents(url: url, resolvingAgainstBaseURL: false),
              let queryItems = components.queryItems,
              !queryItems.isEmpty
              else { return nil }

        let rawPath = url.path
        let label = rawPath.hasPrefix("/") ? String(rawPath.dropFirst()) : rawPath
        if let colonIndex = label.firstIndex(of: ":") {
            let labelIssuer = String(label[..<colonIndex]).trimmingCharacters(in: .whitespaces)
            name = String(label[label.index(after: colonIndex)...]).trimmingCharacters(in: .whitespaces)
            issuer = labelIssuer.isEmpty ? nil : labelIssuer
        } else {
            name = label.trimmingCharacters(in: .whitespaces)
            issuer = nil
        }

        password.timeBased = host == "totp"
        var seenParameters = Set<String>()
        for queryItem in queryItems {
            let parameterName = queryItem.name.lowercased()
            switch parameterName {
            case "secret":
                guard seenParameters.insert(parameterName).inserted,
                      let secretString = queryItem.value,
                      let secret = Data(base32Encoded: secretString),
                      !secret.isEmpty else { return nil }
                password.secret = secret
            case "algorithm":
                guard seenParameters.insert(parameterName).inserted,
                      let value = queryItem.value?.uppercased() else { return nil }
                switch value {
                case "SHA1": password.algorithm = .sha1
                case "SHA256": password.algorithm = .sha256
                case "SHA512": password.algorithm = .sha512
                default: return nil
                }
            case "digits":
                guard seenParameters.insert(parameterName).inserted,
                      let string = queryItem.value,
                      let digits = Int(string),
                      (6...9).contains(digits) else { return nil }
                password.digits = digits
            case "issuer":
                guard seenParameters.insert(parameterName).inserted,
                      let queryIssuer = queryItem.value?.trimmingCharacters(in: .whitespaces),
                      !queryIssuer.isEmpty else { return nil }
                if let labelIssuer = issuer,
                   labelIssuer.caseInsensitiveCompare(queryIssuer) != .orderedSame {
                    return nil
                }
                issuer = queryIssuer
            case "counter":
                guard seenParameters.insert(parameterName).inserted,
                      let string = queryItem.value,
                      let counter = Int(string),
                      counter >= 0 else { return nil }
                password.counter = counter
            case "period":
                guard seenParameters.insert(parameterName).inserted,
                      let string = queryItem.value,
                      let period = Int(string),
                      (1...86_400).contains(period) else { return nil }
                password.period = period
            default:
                break
            }
        }
        if password.secret.isEmpty { return nil }
    }

    required init?(coder: NSCoder) {
        guard let secret = coder.decodeObject(of: NSData.self, forKey: "secret") as? Data else { return nil }
        guard coder.containsValue(forKey: "algorithm") else { return nil }
        guard let algorithm = Algorithm(rawValue: coder.decodeInt32(forKey: "algorithm")) else { return nil }
        password.algorithm = algorithm
        password.secret = secret
        password.digits = Int(coder.decodeInt32(forKey: "digits"))
        password.timeBased = coder.decodeBool(forKey: "timeBased")
        password.counter = Int(coder.decodeInt32(forKey: "counter"))
        password.period = Int(coder.decodeInt32(forKey: "period"))

        name = coder.decodeObject(of: NSString.self, forKey: "name") as? String
        issuer = coder.decodeObject(of: NSString.self, forKey: "issuer") as? String
    }

    func encode(with coder: NSCoder) {
        coder.encode(password.timeBased, forKey: "timeBased")
        coder.encode(password.algorithm.rawValue, forKey: "algorithm")
        coder.encode(Int32(password.digits), forKey: "digits")
        coder.encode(password.secret, forKey: "secret")
        coder.encode(Int32(password.counter), forKey: "counter")
        coder.encode(Int32(password.period), forKey: "period")
        coder.encode(name, forKey: "name")
        coder.encode(issuer, forKey: "issuer")
    }

    override func isEqual(_ object: Any?) -> Bool {
        guard let other = object as? Account else { return false }
        return name == other.name && issuer == other.issuer && password == other.password
    }

    override var hash: Int { 
        var hasher = Hasher()
        hasher.combine(name)
        hasher.combine(issuer)
        hasher.combine(password)
        return hasher.finalize()
    }

    override var description: String {
        guard let issuer = issuer, issuer.count > 0 else { return name ?? "" }
        guard let name = name, name.count > 0 else { return issuer }
        return "\(issuer) (\(name))"
    }
}
