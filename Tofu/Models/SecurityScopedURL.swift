import Foundation
import os

extension URL {

    /// Create a security-scoped URL object from a URL already granted with read-write access.
    ///
    /// - Returns: A `SecurityScopedURL` object wrapping the given URL.
    public func securityScoped() -> SecurityScopedURL {
        return SecurityScopedURL(inheritingExistingScopeOf: self)
    }

    /// Returns a version of the URL that is standardized and has its symbolic links resolved. Calling this may hit the disk.
    public func normalized() -> URL {
        return self.standardizedFileURL.resolvingSymlinksInPath()
    }
}

public enum SecurityScopedURLError: Error {
    case invalidUrl
    case accessDenied
    case bookmarkResolutionFailed(_ underlyingError: Error)
}

public final class SecurityScopedURL: NSObject, Sendable {

    /// Create a security-scoped URL object from a file URL already granted with read-write access. This URL will not
    /// have managed scope - it's up to the caller to manage that directly if needed.
    ///
    /// - Parameter url: The URL that's already been granted access.
    public init(inheritingExistingScopeOf url: URL) {
        assert(url.isFileURL, "Requires a file URL")
        let key = url.normalized()
        self.url = url
        self.cacheKey = key
        self.isManagedScope = false
        SecurityScopedURL.noteAccessingAlreadyScopedURL(key: key)
        self.wasGivenStaleBookmarkData = false
    }
    
    /// Create a security-scoped URL object from a file URL passed to us as already accessible by the system (i.e.,
    /// file pickers, drag-and-drop, and so on). This method will attempt to handle the inconsistencies between the
    /// various platforms and environments (iOS, Catalyst, Mac-native, etc) by falling back to a "wrapped" URL style
    /// (i.e., equivalent to intialising the object with `.init(inheritingExistingScopeOf:)`) if the system indicates
    /// that `startAccessingSecurityScopedResource()` failed.
    ///
    /// - Note: Only use this initialiser if you're confident that the system has granted access to the given URL. This
    ///         initialiser will *not* throw an error if the URL isn't actually accessible.
    ///
    /// - Parameter url: The URL.
    /// - Throws: Throws if an invalid URL was passed (i.e., not a file URL).
    public init(accessingSystemProvidedURL url: URL) throws {
        guard url.isFileURL else { throw SecurityScopedURLError.invalidUrl }
        let key = url.normalized()
        let result = SecurityScopedURL.attemptToAccess(url: url, key: key, failureBehavior: .inheritExistingScope)
        guard result != .denied else {
            throw SecurityScopedURLError.accessDenied
        }
        self.url = url
        self.cacheKey = key
        self.isManagedScope = (result == .managed)
        self.wasGivenStaleBookmarkData = false
    }

    /// Attempt to create a security-scoped URL object by explicitly requesting access to the given URL.
    ///
    /// This should only be used when attempting to get access to a persisted URL that wasn't persisted using
    /// security-scoped bookmark data. URLs that already have access granted to them should use `init(inheritingExistingScopeOf:)`.
    ///
    /// - Parameter url: The URL to attempt to gain access to.
    /// - Throws: Throws if an invalid URL was passed (i.e., not a file URL), or if requesting access to the URL
    ///           from the system fails.
    public init(explicitlyRequestingAccessTo url: URL) throws {
        guard url.isFileURL else { throw SecurityScopedURLError.invalidUrl }
        let key = url.normalized()
        let result = SecurityScopedURL.attemptToAccess(url: url, key: key, failureBehavior: .fail)
        guard result != .denied else {
            throw SecurityScopedURLError.accessDenied
        }
        self.url = url
        self.cacheKey = key
        self.isManagedScope = (result == .managed)
        self.wasGivenStaleBookmarkData = false
    }

    /// Attempts to initialise a security-scoped URL with read-write access using the given bookmark data.
    ///
    /// - Parameter bookmarkData: The bookmark data.
    /// - Returns: A `SecurityScopedURL` object managing access to the URL from the given bookmark-
    /// - Throws: Throws if resolving the bookmark failed or if access to the URL was denied.
    public init(bookmarkData: Data) throws {
        var isStale: Bool = false
        #if os(iOS) && !targetEnvironment(macCatalyst)
        let resolvedURL = try URL(resolvingBookmarkData: bookmarkData, options: [.withoutUI, .withoutMounting],
                                  relativeTo: nil, bookmarkDataIsStale: &isStale)
        #else
        let resolvedURL = try URL(resolvingBookmarkData: bookmarkData, options: [.withoutUI, .withoutMounting, .withSecurityScope],
                                  relativeTo: nil, bookmarkDataIsStale: &isStale)
        #endif

        let key = resolvedURL.normalized()
        let result = SecurityScopedURL.attemptToAccess(url: resolvedURL, key: key, failureBehavior: .inheritExistingScope)
        guard result != .denied else {
            throw SecurityScopedURLError.accessDenied
        }

        self.url = resolvedURL
        self.cacheKey = key
        self.isManagedScope = (result == .managed)
        self.wasGivenStaleBookmarkData = isStale
    }

    private override init() { abort() }

    public override func isEqual(_ object: Any?) -> Bool {
        guard let other = object as? SecurityScopedURL else { return false }
        return (other.cacheKey == self.cacheKey)
    }

    public override var hash: Int {
        return cacheKey.hashValue
    }

    deinit {
        SecurityScopedURL.noteNoLongerAccessing(key: cacheKey, isManagedScope: isManagedScope)
    }

    /// The security-scoped URL. This value may be different to the original (pre-scoped) URL if the original
    /// value contained symbolic links.
    public let url: URL

    private let cacheKey: URL
    private let isManagedScope: Bool

    /// Returns `true` if the object was initialised with stale bookmark data.
    public let wasGivenStaleBookmarkData: Bool

    /// Attempt to generate security-scoped bookmark data from the URL.
    ///
    /// - Returns: The bookmark data, or `nil` if bookmark creation failed.
    public func generateBookmarkData() throws -> Data {
        #if os(iOS)
        return try url.bookmarkData(options: [], includingResourceValuesForKeys: nil, relativeTo: nil)
        #else
        return try url.bookmarkData(options: [.withSecurityScope], includingResourceValuesForKeys: nil, relativeTo: nil)
        #endif
    }

    //MARK: - URL tracking

    private enum AccessFailureBehavior {
        case fail
        case inheritExistingScope
    }

    private enum AccessResult {
        case managed
        case inherited
        case denied
    }

    private struct CacheEntry {
        var managedURL: URL?
        var managedCount: Int
        var inheritedCount: Int
    }

    private static let logger = Logger(
        subsystem: Bundle.main.bundleIdentifier ?? "org.danielkennett.twofu",
        category: "SecurityScopedURL"
    )

    // We have to deal with two kinds of URLs - ones that are given to us with access already granted (from open
    // panels, etc), and ones that are created from bookmark data which need us to explicitly deal with access.
    // We need to manage them differently, but we want the rest of our codebase to not actually care.
    private nonisolated(unsafe) static var _unsafe_urlCache = [URL: CacheEntry]()
    private nonisolated(unsafe) static let urlCacheLock: os_unfair_lock_t = {
        var lock: os_unfair_lock_t
        lock = UnsafeMutablePointer<os_unfair_lock_s>.allocate(capacity: 1)
        lock.initialize(to: os_unfair_lock())
        return lock
    }()

    private static func attemptToAccess(url: URL, key: URL, failureBehavior: AccessFailureBehavior) -> AccessResult {
        // Only reuse a cached scope if an active managed scope already succeeded.
        // Otherwise explicitly call startAccessingSecurityScopedResource() on the original URL.
        os_unfair_lock_lock(urlCacheLock)
        defer { os_unfair_lock_unlock(urlCacheLock) }

        if var entry = _unsafe_urlCache[key], entry.managedCount > 0 {
            entry.managedCount += 1
            _unsafe_urlCache[key] = entry
            logger.debug("Incremented managed scope count for \(key.path, privacy: .private) (managed: \(entry.managedCount), inherited: \(entry.inheritedCount))")
            return .managed
        } else if url.startAccessingSecurityScopedResource() {
            var entry = _unsafe_urlCache[key] ?? CacheEntry(managedURL: nil, managedCount: 0, inheritedCount: 0)
            entry.managedURL = url
            entry.managedCount += 1
            _unsafe_urlCache[key] = entry
            logger.debug("Started managed security-scoped access for \(key.path, privacy: .private)")
            return .managed
        } else if failureBehavior == .inheritExistingScope {
            var entry = _unsafe_urlCache[key] ?? CacheEntry(managedURL: nil, managedCount: 0, inheritedCount: 0)
            entry.inheritedCount += 1
            _unsafe_urlCache[key] = entry
            logger.debug("Inheriting existing scope for \(key.path, privacy: .private) after startAccessingSecurityScopedResource() returned false")
            return .inherited
        } else {
            logger.error("Failed to obtain security-scoped access for \(key.path, privacy: .private)")
            return .denied
        }
    }

    private static func noteAccessingAlreadyScopedURL(key: URL) {
        os_unfair_lock_lock(urlCacheLock)
        defer { os_unfair_lock_unlock(urlCacheLock) }

        if var entry = _unsafe_urlCache[key] {
            entry.inheritedCount += 1
            _unsafe_urlCache[key] = entry
            logger.debug("Incremented inherited scope count for \(key.path, privacy: .private) (managed: \(entry.managedCount), inherited: \(entry.inheritedCount))")
        } else {
            _unsafe_urlCache[key] = CacheEntry(managedURL: nil, managedCount: 0, inheritedCount: 1)
            logger.debug("Tracking inherited scope for \(key.path, privacy: .private)")
        }
    }

    private static func noteNoLongerAccessing(key: URL, isManagedScope: Bool) {
        os_unfair_lock_lock(urlCacheLock)
        defer { os_unfair_lock_unlock(urlCacheLock) }

        guard var entry = _unsafe_urlCache[key] else { return }
        if isManagedScope {
            if entry.managedCount > 0 {
                entry.managedCount -= 1
            }
            if entry.managedCount == 0, let managedURL = entry.managedURL {
                logger.debug("Stopping managed security-scoped access for \(key.path, privacy: .private)")
                managedURL.stopAccessingSecurityScopedResource()
                entry.managedURL = nil
            }
        } else {
            if entry.inheritedCount > 0 {
                entry.inheritedCount -= 1
            }
        }

        logger.debug("Decremented scope count for \(key.path, privacy: .private) (managed: \(entry.managedCount), inherited: \(entry.inheritedCount))")
        if entry.managedCount == 0 && entry.inheritedCount == 0 {
            _unsafe_urlCache.removeValue(forKey: key)
        } else {
            _unsafe_urlCache[key] = entry
        }
    }
}
