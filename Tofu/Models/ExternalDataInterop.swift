import Foundation
import CryptoKit
import CommonCrypto
import UniformTypeIdentifiers
import Security
import Darwin

class ExternalDataInterop {

    enum ExternalDataInteropError: Error {
        case invalidPasscode
        case invalidData
        case encryptionFailed
    }

    /// The UTType of the migration file.
    static var migrationDocumentType: UTType {
        return UTType(exportedAs: "org.danielkennett.twofu.migration", conformingTo: .data)
    }
    
    /// Check if the given file appears to be a valid migration document.
    static func appearsToBeValidMigrationDocument(at url: URL) -> Bool {
        // We can't tell *that* much without the encryption key, but we can give it a good guess.
        guard let data = try? Data(contentsOf: url) else { return false }
        let decodedContainer = try? NSKeyedUnarchiver.unarchivedObject(ofClass: EncryptedAccountContainer.self, from: data)
        return (decodedContainer != nil)
    }

    /// Encrypt the given accounts with the given passcode. A random salt will be generated.
    func encryptedData(for accounts: [Account], with passcode: String) throws -> Data {
        var encodedAccounts = try NSKeyedArchiver.archivedData(withRootObject: accounts, requiringSecureCoding: true)
        defer { EncryptedAccountContainer.wipeData(&encodedAccounts) }
        let container = try EncryptedAccountContainer(encrypting: encodedAccounts,
                                                      with: .aesGCMWithSalted256BitSHAPBKDF2DerivedKeyAndHeaderAAD,
                                                      password: passcode)
        return try NSKeyedArchiver.archivedData(withRootObject: container, requiringSecureCoding: true)
    }

    /// Attempt to decrypt the given accounts with using the given passcode.
    func decryptAccounts(from encryptedAccountData: Data, with passcode: String) throws -> [Account] {

        guard let decodedContainer = try NSKeyedUnarchiver.unarchivedObject(ofClass: EncryptedAccountContainer.self,
                                                                            from: encryptedAccountData) else {
            throw ExternalDataInteropError.invalidData
        }

        var decryptedData = try decodedContainer.decryptedData(with: passcode)
        defer { EncryptedAccountContainer.wipeData(&decryptedData) }

        guard let accounts: [Account] = try {
            let unarchiver = try NSKeyedUnarchiver(forReadingFrom: decryptedData)
            unarchiver.requiresSecureCoding = true
            defer { unarchiver.finishDecoding() }
            return unarchiver.decodeObject(of: [NSArray.self, Account.self], forKey: NSKeyedArchiveRootObjectKey) as? [Account]
        }() else {
            throw ExternalDataInteropError.invalidData
        }
        return accounts
    }

    /// This class encapsulates the encryption/decryption implementation details.
    @objc(EncryptedAccountContainer) private class EncryptedAccountContainer: NSObject, NSSecureCoding {

        static let supportsSecureCoding: Bool = true

        enum Algorithm: Int {
            // Legacy: AES-GCM with a 256-bit encryption key derived with PBKDF2-HMAC-SHA256 (no header AAD).
            case aesGCMWithSalted256BitSHAPBKDF2DerivedKey = 0
            // AES-GCM with a 256-bit encryption key derived with PBKDF2-HMAC-SHA256 and header (algorithm, rounds, salt) bound as AAD.
            case aesGCMWithSalted256BitSHAPBKDF2DerivedKeyAndHeaderAAD = 1
        }

        static func wipeData(_ data: inout Data) {
            guard !data.isEmpty else { return }
            data.withUnsafeMutableBytes { buffer in
                if let baseAddress = buffer.baseAddress {
                    _ = memset_s(baseAddress, buffer.count, 0, buffer.count)
                }
            }
        }

        private static func associatedData(algorithm: Algorithm, rounds: Int, salt: Data) -> Data {
            var aad = Data()
            var algBE = Int64(algorithm.rawValue).bigEndian
            var roundsBE = Int64(rounds).bigEndian
            var saltLenBE = UInt64(salt.count).bigEndian
            withUnsafeBytes(of: &algBE) { aad.append(contentsOf: $0) }
            withUnsafeBytes(of: &roundsBE) { aad.append(contentsOf: $0) }
            withUnsafeBytes(of: &saltLenBE) { aad.append(contentsOf: $0) }
            aad.append(salt)
            return aad
        }

        /// Initialise a container with the given unencrypted data. The data will be encrypted with the given algorithm
        /// using sensible defaults for it. If a salt is needed, it'll be randomly generated.
        init(encrypting unEncryptedData: Data, with algorithm: Algorithm, password: String) throws {

            // 600k figure from https://cheatsheetseries.owasp.org/cheatsheets/Password_Storage_Cheat_Sheet.html#pbkdf2
            self.rounds = 600_000
            self.algorithm = algorithm

            var saltBytes = Data(repeating: 0, count: 16)
            let randomStatus = saltBytes.withUnsafeMutableBytes { buffer -> OSStatus in
                guard let baseAddress = buffer.baseAddress else { return errSecParam }
                return SecRandomCopyBytes(kSecRandomDefault, buffer.count, baseAddress)
            }
            guard randomStatus == errSecSuccess else {
                throw ExternalDataInteropError.encryptionFailed
            }
            self.salt = saltBytes

            super.init()
            let key = try encryptionKey(from: password, salt: salt, rounds: rounds)
            let sealedBox: AES.GCM.SealedBox
            switch algorithm {
            case .aesGCMWithSalted256BitSHAPBKDF2DerivedKey:
                sealedBox = try AES.GCM.seal(unEncryptedData, using: key)
            case .aesGCMWithSalted256BitSHAPBKDF2DerivedKeyAndHeaderAAD:
                let aad = Self.associatedData(algorithm: algorithm, rounds: rounds, salt: salt)
                sealedBox = try AES.GCM.seal(unEncryptedData, using: key, authenticating: aad)
            }
            guard let combined = sealedBox.combined else {
                throw ExternalDataInteropError.encryptionFailed
            }
            self.encryptedData = combined
        }

        required init?(coder: NSCoder) {
            let rounds = coder.decodeInteger(forKey: "rounds")
            guard rounds > 0, let salt = coder.decodeObject(of: NSData.self, forKey: "salt") as? Data,
                  let algorithm = Algorithm(rawValue: coder.decodeInteger(forKey: "algorithm")),
                  let encryptedData = coder.decodeObject(of: NSData.self, forKey: "payload") as? Data else {
                return nil
            }

            self.salt = salt
            self.rounds = rounds
            self.algorithm = algorithm
            self.encryptedData = encryptedData
        }

        let salt: Data
        let rounds: Int
        let algorithm: Algorithm
        private(set) var encryptedData: Data = Data()

        func encode(with coder: NSCoder) {
            coder.encode(salt, forKey: "salt")
            coder.encode(rounds, forKey: "rounds")
            coder.encode(algorithm.rawValue, forKey: "algorithm")
            coder.encode(encryptedData, forKey: "payload")
        }

        func decryptedData(with password: String) throws -> Data {
            let key = try encryptionKey(from: password, salt: salt, rounds: rounds)
            let sealedBox = try AES.GCM.SealedBox(combined: encryptedData)
            switch algorithm {
            case .aesGCMWithSalted256BitSHAPBKDF2DerivedKey:
                return try AES.GCM.open(sealedBox, using: key)
            case .aesGCMWithSalted256BitSHAPBKDF2DerivedKeyAndHeaderAAD:
                let aad = Self.associatedData(algorithm: algorithm, rounds: rounds, salt: salt)
                return try AES.GCM.open(sealedBox, using: key, authenticating: aad)
            }
        }

        /// Generate an encryption/decryption key for the given passcode.
        private func encryptionKey(from passcode: String, salt: Data, rounds: Int) throws -> SymmetricKey {
            guard !passcode.isEmpty else { throw ExternalDataInteropError.invalidPasscode }
            var keyData = try derivedPBKDF2Key(from: passcode, salt: salt, keySize: .bits256, rounds: rounds)
            defer { Self.wipeData(&keyData) }
            return SymmetricKey(data: keyData)
        }

        /// Generate a PBKDF2 derived key from the given password, salt, and rounds.
        private func derivedPBKDF2Key(from password: String, salt saltData: Data, keySize: SymmetricKeySize, rounds: Int) throws -> Data {

            // To perform PBKDF2 key derivation, we need to use CommonCrypto, which isn't very Swift-y.
            var passwordData = Data(password.utf8)
            defer { Self.wipeData(&passwordData) }
            let passwordLength = passwordData.count
            let saltLength = saltData.count

            let derivedKeyByteLength = keySize.bitCount / 8
            var derivedKeyData = Data(repeating: 0, count: derivedKeyByteLength)

            let derivationStatus: Int32 = derivedKeyData.withUnsafeMutableBytes { derivedKeyBytes in
                saltData.withUnsafeBytes { saltBytes in
                    passwordData.withUnsafeBytes { passwordBytes in
                        let keyBuffer: UnsafeMutablePointer<UInt8> = derivedKeyBytes.baseAddress!.assumingMemoryBound(to: UInt8.self)
                        let saltBuffer: UnsafePointer<UInt8> = saltBytes.baseAddress!.assumingMemoryBound(to: UInt8.self)
                        let passwordBuffer: UnsafePointer<CChar>? = passwordBytes.baseAddress?.assumingMemoryBound(to: CChar.self)
                        return CCKeyDerivationPBKDF(CCPBKDFAlgorithm(kCCPBKDF2), passwordBuffer, passwordLength, saltBuffer, saltLength,
                                                    CCPseudoRandomAlgorithm(kCCPRFHmacAlgSHA256), UInt32(rounds),
                                                    keyBuffer, derivedKeyByteLength)
                    }
                }
            }

            guard derivationStatus == kCCSuccess else {
                Self.wipeData(&derivedKeyData)
                throw ExternalDataInteropError.encryptionFailed
            }
            return derivedKeyData
        }
    }
}
