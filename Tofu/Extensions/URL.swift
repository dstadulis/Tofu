import Foundation

extension URL {

    var isInAppInbox: Bool {
        guard isFileURL else { return false }
        do {
            var inboxUrl = try FileManager.default.url(for: .documentDirectory, in: .userDomainMask, appropriateFor: nil, create: false)
            inboxUrl.appendPathComponent("Inbox", isDirectory: true)
            let inboxDirPath = inboxUrl.standardizedFileURL.resolvingSymlinksInPath().path
            let inboxPrefix = inboxDirPath.hasSuffix("/") ? inboxDirPath : inboxDirPath + "/"

            let standardizedSelf = standardizedFileURL
            if (try? standardizedSelf.resourceValues(forKeys: [.isSymbolicLinkKey]).isSymbolicLink) == true {
                return false
            }

            let parentPath = standardizedSelf.deletingLastPathComponent().resolvingSymlinksInPath().path
            let parentInInbox = (parentPath == inboxDirPath) || parentPath.hasPrefix(inboxPrefix)
            guard parentInInbox else { return false }

            let resolvedPath = standardizedSelf.resolvingSymlinksInPath().path
            return resolvedPath.hasPrefix(inboxPrefix)
        } catch _ {
            return false
        }
    }
}
