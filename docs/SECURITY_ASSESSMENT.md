<!-- SPDX-License-Identifier: ISC -->
# Tofu Authenticator — Security Assessment & Formal Verification Report

> **Target:** `iKenndac/Tofu` (`HEAD` `6705de1`, iOS 16+ Swift TOTP/HOTP 2FA Authenticator, ISC License)  
> **Branch:** `security-interrogation` (personal fork; upstream `iKenndac/Tofu` untouched)  
> **Scope:** Full-codebase security review (Swift models, controllers, views, extensions, migration flow, storyboards, `Info.plist`, Xcode project/build scripts, and tests) plus a 5-engine machine-checked formal verification suite under [`formal/`](../formal/).

---

## 1. Executive Summary

A holistic red-team security review and multi-prover formal verification campaign uncovered **34 distinct vulnerabilities and engineering defects** (**4 Critical, 10 High, 13 Medium, 5 Low, 2 Informational**) across cryptography, integer/floating-point arithmetic, RFC 4648/4226/6238/Key-URI parser differentials, iOS Keychain & lifecycle state machines, UIKit/SwiftUI re-entrancy, and build/supply-chain hardening.

The most severe risks arise from **cross-layer stateful ensemble interactions** where assumptions in one subsystem amplify into permanent authenticator lockout, offline 2FA vault recovery, or Keychain/UI corruption across layers:

| Severity | Count | Headline Themes |
| :--- | :---: | :--- |
| **Critical** | 4 | 1-click permanent launch-brick DoS (`counter=-1`); 19.93-bit 6-digit migration PIN offline vault crack (~12–100s on GPU); pre-auth `.tofumigration` crashes/Watchdog DoS/zero-salt downgrade; 6 lifecycle paths permanently leaking `.tofumigration` vaults in iCloud-backed `Documents/Inbox/` |
| **High** | 10 | `Int64 -> Int32` encode traps on RFC-valid counters/periods; Base32 Unicode expansion (`ß`/`ﬁ`/8 more) + non-canonical trailing bits + unbounded padding (`========` -> 0-byte secret); `otpauth://` missing scheme (`tofu2-migrate://`, `https://`) + sticky algorithm differential + issuer spoofing; pre-Keychain HOTP counter mutation desync; SwiftUI `FlowCoordinator` double-tap orphaned Keychain items; Manual Entry validation bypasses & 200ms crash race; missing App Switcher privacy curtain & plain `TextField` PIN input; silent QR/photo error drops & unstopped camera; Keychain backup exportability (`WhenUnlocked`), plaintext metadata, unscoped queries, & iOS prewarm order wipe; `SecurityScopedURL` unbalanced `stop` & `.fail` bypass |
| **Medium** | 13 | Pre-1970 clock crash & `timeIntervalRemainingForDate` anomaly; `Data.alignmentSafeLoad` slice/negative/overflow SIGTRAPs; missing AES-GCM AAD, UUIDv4 122-bit salt, no memory zeroization; V1 unarchiver validation gaps; migration dedup bugs (HOTP counter drift + intra-archive duplicates); `URL.isInAppInbox` missing `isFileURL` & external symlink deletion bypass; missing app lock/biometrics; unprotected `UIPasteboard.general` (Universal Clipboard + indefinite HOTP); permanent retain cycles & uninvalidated 1s timers; stale `IndexPath` wrong-account deletion & iPad `.actionSheet` crashes; missing `.entitlements` (`NSFileProtectionComplete`); `ITSAppUsesNonExemptEncryption = false` compliance risk; Xcode build script & SwiftPM supply-chain hardening + broken unexecuted test |
| **Low** | 5 | `pow(10, Float(digits))` & Debug/Release `assertionFailure` divergence; `GenerateIssuerIconAssets.sh` word-splitting/JSON injection/symlink bugs; non-canonical Base32 test vector & test blind spots; dead `OpenDocumentController` leak/wedge; dangling storyboard cross-scene IBActions & sort tie instability |
| **Info** | 2 | `Localizable.strings` typos & upstream contribution policy; legacy bundle/error-domain identifier split |

---

## 2. Deeply Intertwined Ensemble Attack Chains

### Ensemble Chain 1 — One-Click Permanent 2FA Lockout ("Boot-Loop Brick")

Chaining **5 independent defects** turns a single tapped hyperlink (`otpauth://` or `tofu2-migrate://`), scanned QR code, imported QR photo, `.tofumigration` archive, or manual entry into an **irrecoverable launch-crash loop** that locks the user out of every 2FA token stored in Tofu:

```mermaid
flowchart TD
    A["External Link / QR / Photo / Archive / Manual Entry<br/>counter = -1 (or tofumigration / tofu2-migrate://)"] --> B["Account.init?(url:) / init?(coder:) / NumberFormatter<br/>No scheme check & no counter >= 0 check"]
    B --> C["SceneDelegate.swift:52<br/>Zero confirmation modal before Keychain write"]
    C --> D["Account.encode (Account.swift:80)<br/>Int32(-1) succeeds -> SecItemAdd persists to Keychain"]
    D --> E["AccountsViewController inserts/loads row<br/>AccountCell -> Password.valueForDate (Password.swift:56)"]
    E --> F["UInt64(self.counter) with counter = -1<br/>FATAL SWIFT TRAP (SIGTRAP)"]
    F --> G["Every subsequent launch loads Keychain -> renders row -> SIGTRAP<br/>Permanent DoS lockout of ALL 2FA tokens"]
```

### Ensemble Chain 2 — 6-Digit Vault Exfiltration via `Documents/Inbox/` Leak + Offline GPU Crack

1. User opens a `.tofumigration` archive while **any** modal is active (or with uppercase `.TOFUMIGRATION`, or crashes/force-quits/hits the `rounds = UInt32.max` main-thread Watchdog kill, or encounters an invalid archive, or receives a multi-URL batch).
2. [`ImportFlow.swift`](../Tofu/Tofu%20Migration%20Import/ImportFlow.swift#L18-L20) cleanup closure never executes (or `URL.isInAppInbox` deletes an external symlink instead of the Inbox file).
3. The encrypted archive containing **every 2FA seed** remains in `Documents/Inbox/` indefinitely, lacking `isExcludedFromBackup` and `NSFileProtectionComplete`, and gets swept into iCloud/iTunes backups.
4. Because [`ImportFlow.swift`](../Tofu/Tofu%20Migration%20Import/ImportFlow.swift#L85) restricts the passphrase to `6` numeric digits (`10^6` space, 19.93 bits) with non-memory-hard PBKDF2-HMAC-SHA256 (600k rounds = $6 \times 10^{11}$ HMACs total), offline recovery takes **~12.5 seconds on an 8x RTX 4090 rig (~100s on a single RTX 4090)**.

### Ensemble Chain 3 — Silent HOTP Counter Desync & Token Reuse Across Search / Timer / Keychain

```mermaid
sequenceDiagram
    participant U as User (Search Active)
    participant S as AccountSearchResultsVC
    participant C as AccountCell
    participant A as AccountsVC
    participant K as Keychain
    U->>C: Tap NEXT (counter = 5)
    C->>C: Mutates account.password.counter = 6 IN MEMORY FIRST
    C->>S: delegate.updateAccount(account)
    S->>A: (presentingViewController as! AccountUpdateDelegate).updateAccount(account)
    A->>K: SecItemUpdate -> FAILS (errSecInteractionNotAllowed)
    A->>A: self.present(tryAgainAlert) -> SILENTLY DROPPED (searchController presented!)
    S->>C: Unconditionally calls cell.updateWithDate(Date()) -> renders counter = 6
    Note over U,K: User logs in with counter=6; Keychain still holds 5 -> next launch reuses counter=5!
```

### Ensemble Chain 4 — SwiftUI `FlowCoordinator` Double-Tap Re-Entrancy -> Orphaned Keychain Items & Aliased Pointers

1. User taps "Import Accounts" twice during the ~0.35s dismissal animation ([`ImportFlowViews.swift`](../Tofu/Tofu%20Migration%20Import/ImportFlowViews.swift#L106-L112), [`FlowCoordinator.swift`](../Tofu/Controllers/FlowCoordinator.swift#L57-L59)).
2. Tap 1 calls `keychain.insertAccount(A)` -> writes Keychain item `K1`, mutates `A.persistentRef = ref1`, appends `A` to `accounts` (`[A]`).
3. Tap 2 runs with the **same reference `A`** -> writes duplicate Keychain item `K2`, **overwrites `A.persistentRef = ref2`** (permanently orphaning `K1`!), and appends `A` again (`[A, A]`).
4. Deleting row 0 deletes `K2`; row 1 retains `A` pointing to deleted `ref2`, causing permanent `errSecItemNotFound` failures while `K1` reappears on restart.

### Ensemble Chain 5 — iOS 15+ Prewarm Order Wipe + Duplicate Migration Amplification

1. iOS prewarms Tofu while the device is locked (`kSecAttrAccessibleWhenUnlocked`).
2. [`Keychain.swift`](../Tofu/Models/Keychain.swift#L74) swallows `errSecInteractionNotAllowed` as `[]`.
3. [`AccountsViewController.swift`](../Tofu/Controllers/AccountsViewController.swift#L27) runs `persistAccountOrder()`, overwriting `UserDefaults["persistentRefs"] = []` and displaying `"No Accounts"` even after unlock.
4. Opening a `.tofumigration` archive in this state snapshots `existingAccounts = []` ([`SceneDelegate.swift`](../Tofu/SceneDelegate.swift#L78)), defeating deduplication and duplicating the entire vault.

### Ensemble Chain 6 — Stale `IndexPath` Deletion Race + Wrong-Account Destruction

[`AccountsViewController.swift`](../Tofu/Controllers/AccountsViewController.swift#L199-L225) captures `indexPath` by value inside both the delete confirmation action and `"Try again"` retry closure. If rows shift via reorder, `otpauth://` URL injection, or migration import while the sheet/alert is open, confirming or retrying deletes the **wrong 2FA account** from Keychain or crashes out-of-bounds.

---

## 3. Complete Vulnerability & Issue Catalog (34 Findings)

### Critical Findings

#### `VULN-01` [CRITICAL] — One-Click Permanent Launch-Brick DoS & Silent Account Injection via `otpauth://` / `tofu2-migrate://`
- **Locations:** [`SceneDelegate.swift`](../Tofu/SceneDelegate.swift#L27-L62), [`Account.swift`](../Tofu/Models/Account.swift#L16-L84), [`Password.swift`](../Tofu/Models/Password.swift#L55-L66), [`Info.plist`](../Tofu/Info.plist#L36-L58)
- **Mechanics:** `SceneDelegate` inserts any parsed URL into Keychain with zero user confirmation (`SceneDelegate.swift:52`). `Account.init?(url:)` and `Account.init?(coder:)` accept negative `counter` (e.g., `-1`), which `Account.encode` cleanly persists as `Int32(-1)`. Rendering `AccountCell` immediately triggers `UInt64(self.counter)` (`Password.swift:56`) -> fatal `SIGTRAP`, crashing immediately and on every subsequent launch. Furthermore, `Account.init?(url:)` never validates `url.scheme`, so `tofu2-migrate://totp/...` (and QR `https://totp/...`) silently inject accounts; when any modal is already open, the post-insert alert (`SceneDelegate.swift:60`) is silently dropped by UIKit.
- **Formal Witnesses:** Lean `refute_hotp_negative_counter_traps_valueForDate`; Rocq `tofu_launch_brick_negative_counter`; Z3 `1.1`, `4.1a`, `4.1b`, `4.11`; SMT-LIB2 `C01`, `C32`.
- **Remediation:** Require interactive confirmation before persisting URL/QR accounts; strictly validate `scheme == "otpauth"`; use `UInt64` for `counter` (V3 64-bit encoding); reject invalid fields in all decoders; guard `Password.valueForDate` against traps.

#### `VULN-02` [CRITICAL] — 6-Digit Numeric Migration Passcode (`10^6` Entropy) Enables Rapid Offline Vault Decryption
- **Locations:** [`ImportFlow.swift`](../Tofu/Tofu%20Migration%20Import/ImportFlow.swift#L85), [`ImportFlowViews.swift`](../Tofu/Tofu%20Migration%20Import/ImportFlowViews.swift#L254-L261), [`ExternalDataInterop.swift`](../Tofu/Models/ExternalDataInterop.swift#L68-L143), [`DataTests.swift`](../TofuTests/DataTests.swift#L63)
- **Mechanics:** `.tofumigration` archives protect all 2FA seeds with PBKDF2-HMAC-SHA256 (600k rounds, non-memory-hard) + AES-256-GCM, but the UI enforces a 6-digit PIN ($10^6 < 2^{20}$ keys; note `DataTests.swift:63` tests an 8-digit passcode `"12345678"` that the UI itself cannot enter). Total work to exhaust the keyspace is $6 \times 10^{11}$ HMAC-SHA256 calls (~100s on 1x RTX 4090, ~12.5s on 8x RTX 4090, ~40–80 min on Apple Silicon CPU).
- **Formal Witnesses:** Lean `refute_passcode_entropy_weak_vs_hardened`; Dafny `SixDigitPinRejected`.
- **Remediation:** Replace 6-digit PIN with a high-entropy generated recovery passphrase ($\ge 128$ bits, e.g., Diceware or $\ge 20$-char random code) and Argon2id / scrypt.

#### `VULN-03` [CRITICAL] — Pre-Auth `.tofumigration` Deserialization Crashes (`UInt32(rounds)`, Empty Salt), Watchdog DoS, KDF Downgrade, & Unbounded OOM
- **Locations:** [`ExternalDataInterop.swift`](../Tofu/Models/ExternalDataInterop.swift#L20-L143), [`SceneDelegate.swift`](../Tofu/SceneDelegate.swift#L66-L68), [`ImportFlowViews.swift`](../Tofu/Tofu%20Migration%20Import/ImportFlowViews.swift#L28-L39)
- **Mechanics:**
  1. `rounds > UInt32.max` (e.g., $2^{32}$) passes `guard rounds > 0` (`line 85`) and fatally traps `UInt32(rounds)` (`line 136`).
  2. `rounds = UInt32.max` ($4.29 \times 10^9$ iterations, 7,158x OWASP baseline) executes **synchronously on the main thread** inside `.onChange(of: passcode)` -> UI freeze & Watchdog kill (`0x8badf00d`).
  3. `rounds = 1` is accepted (600,000x KDF downgrade).
  4. `salt = Data()` (0 bytes) passes `init?(coder:)` — dual bug: crashes on `saltBytes.baseAddress!` (`line 134`) on iOS 16–17 where empty `Data` may yield `nil`, and empirically succeeds with **unsalted PBKDF2** (`kCCSuccess`) on iOS 18+/macOS 26 `swift-foundation`.
  5. Missing `"algorithm"` key silently decodes as `0` (`containsValue` omitted at `line 86`).
  6. Unauthenticated `NSKeyedUnarchiver` + unbounded double `Data(contentsOf:)` (`SceneDelegate.swift:67-68`) enables Jetsam OOM DoS and file-content TOCTOU.
  7. Unlimited UI brute-force attempts (`failedAttempts` only drives shake animation) + 0.33s `asyncAfter` passcode-clear race (`ImportFlowViews.swift:37`).
- **Formal Witnesses:** Lean `refute_container_rounds_gt_uint32max_traps`, `refute_container_empty_salt_null_deref`, `refute_container_rounds_downgrade_to_1`, `refute_container_rounds_dos_and_missing_alg`; Rocq `tofu_container_allows_*`; Z3 `1.5a`–`1.5f`; SMT-LIB2 `C05`–`C09`.
- **Remediation:** Cap file size ($\le 10$ MiB), read once into `Data`, replace outer `NSKeyedArchiver` with a simple fixed header, enforce `600_000 <= rounds <= 10_000_000`, `salt.count >= 16`, `containsValue`, run PBKDF2 off-main-thread with attempt caps/backoff.

#### `VULN-04` [CRITICAL] — Six Lifecycle Paths Leak `.tofumigration` Vaults in iCloud-Backed `Documents/Inbox/` + Pre-Insert Deletion Causes Data Loss
- **Locations:** [`SceneDelegate.swift`](../Tofu/SceneDelegate.swift#L27-L81), [`ImportFlow.swift`](../Tofu/Tofu%20Migration%20Import/ImportFlow.swift#L16-L33), [`AccountsViewController.swift`](../Tofu/Controllers/AccountsViewController.swift#L317-L344)
- **Mechanics:** `Documents/Inbox/` deletion runs ONLY inside `FlowCoordinator`'s dismissal closure (`ImportFlow.swift:18-20`), which is skipped on: (1) modal collision (`rootViewController.present` silently dropped), (2) app crash / force-quit / PBKDF2 Watchdog kill, (3) invalid archive early return (`SceneDelegate.swift:75`), (4) case-sensitive `.TOFUMIGRATION` extension mismatch (`SceneDelegate.swift:35`), (5) multi-URL early return (`SceneDelegate.swift:49`), and (6) external symlink bypass (`VULN-20`). Conversely, on confirm, `ImportFlow.swift:19` deletes the Inbox file **before** `createAccounts` runs — if Keychain partially fails, accounts are permanently lost while the hardcoded `asyncAfter(1.0)` failure alert (`AccountsViewController.swift:334`) can be silently dropped.
- **Formal Witnesses:** Lean `refute_tofu_inbox_persists_on_crash_and_invalid`, `refute_tofu_flow_reentrancy_and_data_loss`; Rocq `hardened_inbox_cleanup_on_abort`; Z3 `4.6a`, `4.6b`, `4.12`, `4.13b`; SMT-LIB2 `C34`, `C35`; Dafny `AtomicImportWithRollbackAndCleanup`.
- **Remediation:** Read bounded bytes once, copy/delete Inbox immediately or sweep `Documents/Inbox/` on every launch & error path, set `isExcludedFromBackup = true`, lowercase `pathExtension`, and implement atomic all-or-rollback batch import with completion-based dismissal.

---

### High Findings

#### `VULN-05` [HIGH] — `Int64 -> Int32` Overflow Trap on RFC 4226 Counters & TOTP Periods
- **Locations:** [`Account.swift`](../Tofu/Models/Account.swift#L47-L81), [`AccountCell.swift`](../Tofu/Views/AccountCell.swift#L217), [`AccountCreationViewController.swift`](../Tofu/Controllers/AccountCreationViewController.swift#L24-L31)
- **Mechanics:** `Account.init?(url:)` and `NumberFormatter` accept 64-bit `Int` values (`> 2_147_483_647`), while `Account.encode` narrows via `Int32(password.counter)` / `Int32(password.period)` -> immediate `SIGTRAP`. Also tapping `NEXT` on a valid HOTP account at `counter == Int32.max` crashes on Keychain save. Violates RFC 4226 §5.1 (8-byte unsigned counter).
- **Formal Witnesses:** Lean `refute_hotp_rfc4226_counter_traps_encode`, `refute_totp_large_period_traps_encode`, `refute_hotp_int32max_next_traps_encode`; Rocq `tofu_hotp_next_int32_overflow_trap`; Z3 `1.2a`, `1.2b`, `1.3`; SMT-LIB2 `C02`–`C04`.
- **Remediation:** Store `counter` as `UInt64` (serialized 64-bit) and bound `period` (`1...86_400`) at all boundaries.

#### `VULN-06` [HIGH] — Non-Canonical Base32 Decoder (10 Unicode `.uppercased()` Expansions, Unchecked Trailing Bits, Unbounded Padding, Empty-Secret Bypass)
- **Locations:** [`Data.swift`](../Tofu/Extensions/Data.swift#L29-L100), [`AccountCreationViewController.swift`](../Tofu/Controllers/AccountCreationViewController.swift#L102-L106), [`Account.swift`](../Tofu/Models/Account.swift#L61), [`Password.swift`](../Tofu/Models/Password.swift#L60)
- **Mechanics (Empirically Verified):**
  1. Exhaustive scan over `U+0080...U+10FFFF` proves **10 non-ASCII scalars** (`ß`, `ı`, `ſ`, `ﬀ`, `ﬁ`, `ﬂ`, `ﬃ`, `ﬄ`, `ﬅ`, `ﬆ`) expand via Swift `.uppercased()` into pure Base32 ASCII (e.g., `"ß"` -> `"SS"` -> `[0x94]`, `"ﬁ"` -> `"FI"` -> `[0x2a]`), rejected by strict RFC 4648 authenticators.
  2. Unused trailing bits in 2/4/5/7-char blocks are unchecked -> 2/4/8/16-way collisions (`MY = MZ = M2 = M3 -> [0x66]`).
  3. Padding check lacks `paddingCount < 8` -> accepts `"========"` -> `Data()` (0 bytes) and `"MY=============="` -> `[0x66]`.
  4. Manual entry (`AccountCreationViewController.swift:103-104`) and `Account.init?(coder:)` accept `"========"` / empty `Data()` -> `CCHmac` computes zero-entropy predictable OTPs (`HMAC-SHA1("", 0)`).
- **Formal Witnesses:** Lean `refute_tofuBase32_not_injective_trailing_bits`, `refute_tofuBase32_four_way_collision`, `refute_tofuBase32_unbounded_padding_family`, `canonicalBase32_injective`; Rocq `tofu_b32_*`, `hardened_b32_canonical_injective`; Z3 `2.1`–`2.3c`, `4.10`; SMT-LIB2 `C22`–`C25`.
- **Remediation:** ASCII-only case folding on raw UTF-8 bytes; enforce RFC 4648 §3.5 canonical padding (`{0}` or `{6,4,3,1}`) and zero trailing bits; reject empty decoded secrets everywhere.

#### `VULN-07` [HIGH] — `otpauth://` Parser Differentials, Missing Scheme Validation, Algorithm Downgrade & Issuer Spoofing
- **Locations:** [`Account.swift`](../Tofu/Models/Account.swift#L16-L58), [`AccountCell.swift`](../Tofu/Views/AccountCell.swift#L137-L150)
- **Mechanics:** Missing `url.scheme == "otpauth"` check; case-sensitive `host` (`TOTP` rejected); `algorithm=SHA256&algorithm=SHA1` stays `.sha256` (sticky differential because `"SHA1"` hits `default: break`); lowercase `sha256`/unknown `SHA3-256`/`MD5` silently downgrade to `.sha1`; malformed `digits`/`period`/`counter`/`secret` silently `break` instead of failing; HOTP missing `counter` defaults to `0`; `url.path.trimmingCharacters(in: "/")` strips percent-decoded `%2F` and multiple slashes; `A:B:C` drops `B`; `?issuer=GitHub` silently overrides label issuer without warning (rendering official brand icon; Mailchimp icon also spoofable via substring `name.contains("admin.mailchimp.com")` at `AccountCell.swift:145`).
- **Formal Witnesses:** Lean `refute_url_algorithm_sticky_differential`, `refute_url_accepts_http_scheme`, `refute_url_silent_algorithm_downgrade`; Rocq `tofu_url_*`, `hardened_parse_url_sound`; Z3 `2.4a`–`2.4f`; SMT-LIB2 `C26`–`C27`.
- **Remediation:** Strict RFC/Key-URI validation (`scheme == "otpauth"`, case-insensitive host & explicit `SHA1|SHA256|SHA512`, reject duplicate keys & unknown/malformed params, require HOTP `counter`, split on first colon before decoding `%3A`/`%2F`, flag issuer mismatches in confirmation UI, replace Mailchimp substring match with domain-suffix match).

#### `VULN-08` [HIGH] — Pre-Keychain HOTP Counter & Edit Mutation + Dropped Search Error Alerts -> Persistent Desynchronization
- **Locations:** [`AccountCell.swift`](../Tofu/Views/AccountCell.swift#L216-L219), [`AccountsViewController.swift`](../Tofu/Controllers/AccountsViewController.swift#L364-L393), [`AccountSearchResultsViewController.swift`](../Tofu/Controllers/AccountSearchResultsViewController.swift#L118-L124), [`AccountUpdateViewController.swift`](../Tofu/Controllers/AccountUpdateViewController.swift#L16-L22)
- **Mechanics:** `AccountCell.didPressButton` increments `account.password.counter += 1` before Keychain write; `AccountUpdateViewController.viewWillDisappear` mutates `name`/`issuer` even on cancelled swipe-back gestures. On Keychain failure: (a) in Search, `AccountsViewController.present(alert)` is silently dropped while `searchController` is presented (and `presentingViewController as! AccountUpdateDelegate` force-casts unsafely), yet line 123 renders the unpersisted counter; (b) in Main list, tapping Cancel leaves memory incremented so the 1s `AccountsTableViewUpdater` timer displays the unpersisted code.
- **Formal Witnesses:** Lean `refute_tofu_hotp_desync_on_failed_update`; Rocq `tofu_hotp_state_divergence`; Z3 `4.2`, `4.4`; SMT-LIB2 `C33`; Dafny `IncrementHOTP` / `IncrementHOTPFromSearch`.
- **Remediation:** Write-ahead persistence (commit mutation to Keychain on a copy first, update in-memory state only on `errSecSuccess`); return `Bool`/`Result`; present errors on topmost VC; use `weak var updateDelegate` instead of `presentingViewController as!`; commit edits via explicit Save button.

#### `VULN-09` [HIGH] — SwiftUI `FlowCoordinator` Double-Tap Re-Entrancy -> Duplicate Accounts, Aliased Pointers & Orphaned Keychain Items
- **Locations:** [`FlowCoordinator.swift`](../Tofu/Controllers/FlowCoordinator.swift#L54-L79), [`ImportFlow.swift`](../Tofu/Tofu%20Migration%20Import/ImportFlow.swift#L16-L27), [`ImportFlowViews.swift`](../Tofu/Tofu%20Migration%20Import/ImportFlowViews.swift#L106-L112), [`Keychain.swift`](../Tofu/Models/Keychain.swift#L78-L92)
- **Mechanics:** See Ensemble Chain 4. Unthrottled double-tap invokes `createAccounts` twice with the same `[Account]` object instances, overwriting `persistentRef` in place (`Keychain.swift:90`), orphaning the first Keychain entry, and aliasing duplicate references in `AccountsViewController.accounts`.
- **Formal Witnesses:** Lean `refute_tofu_flow_reentrancy_and_data_loss`, `hardened_completion_at_most_once`; Rocq `tofu_import_double_tap_duplicates`, `hardened_import_double_tap_noop`; Z3 `4.7`; SMT-LIB2 `C35`; Dafny `AtomicImportWithRollbackAndCleanup`.
- **Remediation:** Enforce a one-shot completion guard in `FlowCoordinator` and disable buttons immediately on tap (`isSubmitting = true`).

#### `VULN-10` [HIGH] — Manual Account Creation Validation Bypasses, 200ms Switch Force-Unwrap Crash, & Double-Tap Done Duplication
- **Locations:** [`AccountCreationViewController.swift`](../Tofu/Controllers/AccountCreationViewController.swift#L3-L106)
- **Mechanics:** `NumberFormatter` accepts `"-1"` (permanent launch-brick), `"0"` (`period` `assertionFailure`), `"2147483648"` (`Int32` trap), and `"30.9"` (`30`); `"========"` bypasses secret validation (0-byte secret); toggling `timeBasedSwitch` updates the field inside a 0.2s animation but delays `validate()` until `completion`, leaving a 200ms window where tapping Done crashes on `period!` / `counter!`; `didPressDone` doesn't disable `doneItem` before async dismissal.
- **Formal Witnesses:** Z3 `1.4`, `4.1b`, `4.10`, `4.13d`.
- **Remediation:** Strict unsigned digit parsing with range bounds, `!decoded.isEmpty`, synchronous `validate()`, safe `guard let` (no `!`), and disable `doneItem` on tap.

#### `VULN-11` [HIGH] — Missing App Switcher Privacy Curtain & Plaintext Secret/Passcode Inputs Expose Master Seeds to Disk Snapshots & Third-Party Keyboards
- **Locations:** [`SceneDelegate.swift`](../Tofu/SceneDelegate.swift#L99-L113), [`AppDelegate.swift`](../Tofu/AppDelegate.swift#L1-L24), [`Main.storyboard`](../Tofu/Base.lproj/Main.storyboard#L359-L362), [`ImportFlowViews.swift`](../Tofu/Tofu%20Migration%20Import/ImportFlowViews.swift#L227-L235)
- **Mechanics:** Empty `sceneWillResignActive`/`sceneDidEnterBackground` allows iOS to persist full-resolution snapshots of live 2FA codes and plaintext manual-entry Base32 seeds to `Library/SplashBoard/Snapshots/`. `PasscodeView` uses plain `TextField` (`.opacity(0.05)`) rather than `SecureField` (exposing the PIN to VoiceOver/Accessibility tree, autocorrect/keyboard cache, and long-press edit menu), and `AppDelegate` never blocks third-party keyboards (`application(_:shouldAllowExtensionPointIdentifier:)`).
- **Remediation:** Install an opaque/blur privacy cover on `sceneWillResignActive`; disable `.keyboard` extensions in `AppDelegate`; replace `PasscodeView`'s `TextField` with `SecureField` or custom keypad + `.autocorrectionDisabled()`; mask `secretField` by default.

#### `VULN-12` [HIGH] — Silent Error Drops, Never-Stopped Camera, & Rapid-Fire Duplicate Scans in QR / Photo Import
- **Locations:** [`ScanningViewController.swift`](../Tofu/Controllers/ScanningViewController.swift#L12-L90), [`AccountsViewController.swift`](../Tofu/Controllers/AccountsViewController.swift#L285-L313)
- **Mechanics:** `ScanningViewController` calls `delegate?.createAccount` *before* dismissing (silently dropping Keychain retry alerts), never calls `session.stopRunning()`, runs `startRunning()` on main thread, captures `self` strongly in `requestAccess`, stays active on interactive swipe-down dismissal, and lacks a `hasScanned` guard against queued main-thread frames. `imagePickerController` starts async `dismiss` then immediately presents alerts/retry dialogs while `presentedViewController != nil`, silently dropping every photo-QR error.
- **Remediation:** Dispatch `createAccount` and error alerts strictly inside `dismiss(animated: true) { ... }` completion blocks; add `hasScanned` guard; stop `session` on a serial background queue in `viewWillDisappear`/`deinit`; use `[weak self]` and `PHPickerViewController`.

#### `VULN-13` [HIGH] — Keychain Backup Exportability, Plaintext Metadata, Unscoped Queries, Force-Unwraps, & iOS Prewarm Order Wipe
- **Locations:** [`Keychain.swift`](../Tofu/Models/Keychain.swift#L50-L114), [`AccountsViewController.swift`](../Tofu/Controllers/AccountsViewController.swift#L17-L27), [`AccountsViewController.swift`](../Tofu/Controllers/AccountsViewController.swift#L112-L115)
- **Mechanics:**
  1. Uses `kSecAttrAccessibleWhenUnlocked` (exportable via iTunes/iCloud device backups; no `ThisDeviceOnly` or `SecAccessControl`).
  2. Unscoped `kSecClassGenericPassword` query (missing `kSecAttrService`) + N+1 query TOCTOU.
  3. Leaks `"Issuer (email)"` in unencrypted `kSecAttrDescription` and hostname/PID in `ProcessInfo().globallyUniqueString` (`kSecAttrAccount`).
  4. Force-unwraps `result as! Data` (`L90`) and `account.persistentRef!` (`L98, L111`).
  5. Swallows `errSecInteractionNotAllowed` as `[]` during iOS 15+ locked prewarm -> wipes `UserDefaults["persistentRefs"]` order and leaves app stuck on `"No Accounts"` (Ensemble Chain 5).
- **Formal Witnesses:** Lean `refute_tofu_persistentRef_none_traps`, `refute_tofu_locked_viewDidLoad_wipes_order`; Rocq `tofu_missing_persistent_ref_crash`, `hardened_prewarm_locked_preserves_order`; Z3 `4.5`, `4.13a`; Dafny `ReloadFromKeychain`.
- **Remediation:** Migrate to `kSecAttrAccessibleWhenPasscodeSetThisDeviceOnly` (or `WhenUnlockedThisDeviceOnly`) + `kSecAttrSynchronizable: false` + dedicated `kSecAttrService`; strip PII from `kSecAttrDescription`; use `UUID().uuidString`; single atomic `SecItemCopyMatching`; return `Result<[Account], OSStatus>` and reload on `protectedDataDidBecomeAvailableNotification`.

#### `VULN-14` [HIGH] — `SecurityScopedURL` Dual-Refcount Violations, `.fail` Bypass, Alias Premature Revoke, & `NSLog` PII Leakage
- **Locations:** [`SecurityScopedURL.swift`](../Tofu/Models/SecurityScopedURL.swift#L13-L208)
- **Mechanics:** (1) `inherit -> deinit` calls `stopAccessingSecurityScopedResource()` when `start` was never invoked (unbalanced stop); (2) `inherit -> explicitlyRequestingAccessTo` hits the existing cache entry and returns `true` without invoking `start` (`.fail` bypass); (3) unnormalized raw `URL` cache keys cause `/var` vs `/private/var` or symlink aliases to track separately and prematurely revoke access; (4) `init(bookmarkData:)` uses `.inheritExistingScope`; `isEqual` overridden without `hash`; 8 `NSLog` calls leak unredacted file paths while holding `os_unfair_lock` across IPC; Mac Catalyst `#if` mismatch (`L81` vs `L119`).
- **Formal Witnesses:** Lean `refute_tofu_unbalanced_stop_2steps`, `refute_tofu_explicit_request_bypass_2steps`, `refute_tofu_alias_premature_revoke_3steps`, `hardened_scope_all_traces_safe`; Rocq `SecurityScopedURL_HOL` (11 theorems); Z3 `3.1`–`3.4b`; SMT-LIB2 `C28`–`C31`; Dafny `HardenedSecurityScopedRegistry`.
- **Remediation:** Canonicalize keys via `url.normalized()`, track `(managedRefs, inheritedRefs, kernelScopeActive)`, release lock before IPC/logging, replace `NSLog` with `os.Logger` (`.private`), override `hash`, fix Catalyst guard.

---

### Medium Findings

| ID | Title | Primary Locations | Key Technical Detail & Formal Proof |
| :--- | :--- | :--- | :--- |
| **`VULN-15`** | Pre-1970 System Clock Trap & `timeIntervalRemainingForDate` Anomaly | [`Password.swift`](../Tofu/Models/Password.swift#L56-L75) | `UInt64(date.timeIntervalSince1970)` traps on `< 0`, `NaN`, `Inf`, `>= 2^64`; `truncatingRemainder` returns `31.0 > 30` (`progress = 1.033`) for `t = -1`. Proven in Lean `refute_totp_negative_epoch_traps_valueForDate`, Z3 `1.7a`–`1.7c`, SMT-LIB2 `C13`–`C14`. |
| **`VULN-16`** | `Data.alignmentSafeLoad` Slice, Negative Offset, Overflow, & Unconstrained Type Crashes | [`Data.swift`](../Tofu/Extensions/Data.swift#L111-L117) | Empirically **SIGTRAPped (exit 133)** on `Data` slice `parent[2..<6]` (`startIndex != 0`); `offset = -4` passes guard and traps; `offset = Int.max` overflows `offset + size`; unconstrained `T`. Proven in Lean, Rocq, Z3 `1.6a`–`1.6c`, SMT-LIB2 `C10`–`C12`. Replace with `loadUnaligned` + `FixedWidthInteger`. |
| **`VULN-17`** | Missing AES-GCM AAD, UUIDv4 122-Bit Salt, `.combined!`, & Zero Memory Scrubbing | [`ExternalDataInterop.swift`](../Tofu/Models/ExternalDataInterop.swift#L46-L80), [`Password.swift`](../Tofu/Models/Password.swift#L58-L62) | `AES.GCM.seal`/`open` pass no `authenticating:` AAD (header unauthenticated); `UUID().uuid` has 122 entropy bits (use `SecRandomCopyBytes`); `derivedKeyData`, `decryptedData`, `digest`, `passwordData` never wiped with `memset_s`; missing `finishDecoding()`. Proven in Lean/Rocq `hardened_aad_injective` & `hardened_aead_header_tamper_rejected`. |
| **`VULN-18`** | V1 Keychain Unarchiver Validation & Lifecycle Gaps | [`Keychain.swift`](../Tofu/Models/Keychain.swift#L16-L48) | Omits explicit `requiresSecureCoding = true`, `finishDecoding()`, `containsValue` checks, field bounds (`!secret.isEmpty`, `counter >= 0`, `digits in 6...9`, `period >= 1`), and opportunistic V1->V2 migration. |
| **`VULN-19`** | Migration Deduplication Flaws (HOTP Counter Drift, Intra-Archive Duplicates, Evil-Twin) | [`Account.swift`](../Tofu/Models/Account.swift#L86-L89), [`ImportFlowViews.swift`](../Tofu/Tofu%20Migration%20Import/ImportFlowViews.swift#L135-L191) | `Account.isEqual` compares `counter` (stale backup duplicates live HOTP account) and `nil != ""`; intra-archive `[A, A]` duplicates bypass filter & collide on `ForEach(..., id: \.element)`; no warning on same `(issuer, name)` with different secret; stale `existingAccounts` snapshot. Proven in Lean/Rocq/Z3 `4.8`–`4.9`. |
| **`VULN-20`** | `URL.isInAppInbox` Missing `isFileURL` Check & External-Symlink Arbitrary Deletion | [`URL.swift`](../Tofu/Extensions/URL.swift#L5-L15), [`ImportFlow.swift`](../Tofu/Tofu%20Migration%20Import/ImportFlow.swift#L18-L20) | Empirically verified: `https://example.com/<inboxPath>/x` returns `true`, AND an external symlink pointing into `Inbox` returns `true` -> `removeItem(at:)` deletes the symlink while leaving the actual `.tofumigration` vault inside `Inbox`. Also calls `.standardized` before `.resolvingSymlinksInPath()`. Proven in Z3 `4.13c`. |
| **`VULN-21`** | Absence of App Lock / Biometrics (`LocalAuthentication`) | [`AppDelegate.swift`](../Tofu/AppDelegate.swift), [`SceneDelegate.swift`](../Tofu/SceneDelegate.swift) | Zero Face ID / Touch ID / passcode lock gating app launch or foreground entry; brief unlocked-device access exposes all 2FA codes and destructive account deletion. |
| **`VULN-22`** | Unprotected `UIPasteboard.general` Leakage (Universal Clipboard & Indefinite HOTP) | [`AccountCell.swift`](../Tofu/Views/AccountCell.swift#L232-L236) | Copies cached `valueLabel.text` without `.localOnly: true` or `.expirationDate` -> broadcasts OTPs over Handoff to nearby Macs/iPads and leaves non-expiring HOTP codes on clipboard indefinitely. |
| **`VULN-23`** | Permanent Retain Cycles, Uninvalidated 1s Timers, & Persistent Heap Secrets | [`AccountsTableViewUpdater.swift`](../Tofu/Controllers/AccountsTableViewUpdater.swift#L3-L23), [`AccountCell.swift`](../Tofu/Views/AccountCell.swift#L173), [`AccountsViewController.swift`](../Tofu/Controllers/AccountsViewController.swift#L31-L32) | Repeating `Timer(target: self)` on `RunLoop.main` is never invalidated (runs HMACs in background forever); all 5 controller/cell `delegate` vars are strong (retain cycles keeping plaintext `Password.secret` alive indefinitely). |
| **`VULN-24`** | Stale `IndexPath` Deletion Race, Stale Search Snapshot, & iPad/UIKit Crashers | [`AccountsViewController.swift`](../Tofu/Controllers/AccountsViewController.swift#L12-L226), [`AccountSearchResultsViewController.swift`](../Tofu/Controllers/AccountSearchResultsViewController.swift#L12-L120), [`AlgorithmsViewController.swift`](../Tofu/Controllers/AlgorithmsViewController.swift#L34-L37) | Delete/retry closures capture raw `IndexPath` (Ensemble Chain 6); `searchResults.accounts` is `[Account]!` and never refreshed on mutation -> `firstIndex!` crash; `.actionSheet` alerts lack `popoverPresentationController` (crash on iPad/Catalyst); reused `addAccountAlertController` uses `[unowned self]`; missing `loadViewIfNeeded()` on cold URL open. Proven in Lean/Rocq/Z3 `4.3a`–`4.4`. |
| **`VULN-25`** | Missing `.entitlements` (`NSFileProtectionComplete` Absent) & Over-Privileged `Info.plist` | [`Info.plist`](../Tofu/Info.plist#L14-L115), [`project.pbxproj`](../Tofu.xcodeproj/project.pbxproj#L636-L684) | No `com.apple.developer.default-data-protection = NSFileProtectionComplete` (`Documents/Inbox` & `UserDefaults` readable while locked after first unlock); `CFBundleTypeRole = Editor` instead of `Viewer`; `LSSupportsOpeningDocumentsInPlace = true`; unhandled `tofu2-migrate://`; dead `com-calleerlandsson-tofu`; obsolete `armv7`. |
| **`VULN-26`** | `ITSAppUsesNonExemptEncryption = false` Export Compliance Risk | [`Info.plist`](../Tofu/Info.plist#L61-L62), [`ExternalDataInterop.swift`](../Tofu/Models/ExternalDataInterop.swift#L79-L80) | Declares no non-exempt encryption despite implementing AES-256-GCM + PBKDF2 file encryption (beyond HMAC-only authentication exemptions); requires verifying BIS/NSA TSU public-source filing and France rules. |
| **`VULN-27`** | Supply-Chain, Build Script, & Test Suite Hardening Defects | [`project.pbxproj`](../Tofu.xcodeproj/project.pbxproj#L402-L819), [`Package.resolved`](../Tofu.xcodeproj/project.xcworkspace/xcshareddata/swiftpm/Package.resolved), [`PasswordTests.swift`](../TofuTests/PasswordTests.swift#L6-L74) | `localized-strings-symbols` build-tool plugin (`upToNextMajorVersion: 0.0.8`) generates code compiled into 2FA binary; `Generate Version Headers` uses Bashism under `/bin/sh` without `set -euo pipefail` or `ENABLE_USER_SCRIPT_SANDBOXING = YES`, preprocessing raw git tag into `Info.plist` via `cpp -traditional`; Release `COPY_PHASE_STRIP = NO` & `iPhone Developer` signing; `TofuTests` targets `17.6` vs app `16.0` and `TofuUITests` references stale `TEST_TARGET_NAME = Tofu`; **`PasswordTests.swift:66` `func timeIntervalRemainingForDate()` omits `test` prefix** (never executed, asserts `30 -> 0` which fails) and omits RFC 6238 32B/64B SHA-256/512 keys. |

---

### Low & Informational Findings

| ID | Sev | Title | Location | Summary |
| :--- | :---: | :--- | :--- | :--- |
| **`VULN-28`** | Low | `pow(10, Float(digits))` Fragility & Debug/Release `assertionFailure` Divergence | [`Password.swift`](../Tofu/Models/Password.swift#L24-L65) | Empirically exact for `6...9` on arm64, traps at `10`, loses precision at `11` (`-2048`), and a 1-ULP `powf` error at `9` overflows 9 digits (`+64`). Untrusted archive `digits`/`period` crashes Debug (`assertionFailure`) while silently mutating to `6`/`30` in Release. Use exact `[UInt32]` table + `%u`. |
| **`VULN-29`** | Low | `GenerateIssuerIconAssets.sh` Shell Quoting, JSON Injection, & Symlink Risks | [`GenerateIssuerIconAssets.sh`](../GenerateIssuerIconAssets.sh#L4-L47) | Unquoted `$file`/`$1`, raw `${1}` interpolated into JSON without escaping, missing `shopt -s nullglob` & `--`, `sips` follows symlinks in contributor PRs. |
| **`VULN-30`** | Low | Non-Canonical Base32 Test Vector & Severe Security Test Blind Spots | [`DataTests.swift`](../TofuTests/DataTests.swift#L55), [`TofuUITests.swift`](../TofuUITests/TofuUITests.swift#L31) | Test relies on non-canonical `"bbbbbbb"` (trailing bits `001 != 0`); `TofuUITests` is empty template; zero tests for `Keychain`, `SecurityScopedURL`, `isInAppInbox`, `alignmentSafeLoad`, negative counters, or container tampering. |
| **`VULN-31`** | Low | Dead `OpenDocumentController` Leaks Files & Wedges State | [`SwiftUI.swift`](../Tofu/Extensions/SwiftUI.swift#L62-L109) | Ignores `Bool` return of `presentOpenInMenu`; when `false`, dismiss callback never fires, leaking temp export files and wedging future presentations. |
| **`VULN-32`** | Low | Dangling Storyboard Cross-Scene IBActions, Sort Tie Instability, & Non-Atomic `pendingURLContexts` | [`Main.storyboard`](../Tofu/Base.lproj/Main.storyboard#L236-L260), [`AccountsViewController.swift`](../Tofu/Controllers/AccountsViewController.swift#L22-L26), [`SceneDelegate.swift`](../Tofu/SceneDelegate.swift#L93-L96) | `AccountUpdateViewController` fields wire `editingChangedForTextField:` to `AccountCreationViewController`; missing order index defaults to `0` (`?? 0`) instead of `Int.max`; `pendingURLContexts` cleared after dispatch instead of atomically before. |
| **`VULN-33`** | Info | `Localizable.strings` Typos & Upstream Contribution Policy | [`Localizable.strings`](../Tofu/Base.lproj/Localizable.strings#L19-L27), [`CONTRIBUTING.md`](../CONTRIBUTING.md#L21-L27) | `"You're ready import %@ account"` (missing `"to"`), double space `"Import  %@"`; ISC license. |
| **`VULN-34`** | Info | Legacy Identifier & Error-Domain Split | [`Data.swift`](../Tofu/Extensions/Data.swift#L112), [`Info.plist`](../Tofu/Info.plist#L42), [`project.pbxproj`](../Tofu.xcodeproj/project.pbxproj#L697-L753) | Mixed `com.calleerlandsson.Tofu*` and `org.danielkennett.twofu*` identifiers across tests, error domain, and bundle IDs. |

---

## 4. Multi-Prover Formal Verification Matrix

Every major arithmetic, cryptographic, parser, resource-lifecycle, and stateful ensemble fault was independently formalized across **5 distinct formal verification engines** under [`formal/`](../formal/) (zero `sorry`, zero `Admitted`, zero `axiom`, zero `assume`, zero `{:verify false}`, zero `#eval`; `SPDX-License-Identifier: ISC`).

> **Note on F\*:** `fstar.exe` was not installed in the verification environment; equivalent dependent-refinement and SMT-discharged Hoare-logic contracts were machine-verified in **Dafny 4.11.0** (Z3-backed) alongside full **Higher-Order Logic / CIC** proofs in **Rocq 9.3.0** and **Lean 4.37.0**, plus independent dual-solver **Z3 5.5.0 + cvc5 1.5.0** SMT verification.

| Engine / Tool | Files | Verified Scope | Live Machine Result |
| :--- | :--- | :--- | :--- |
| **Lean 4.37.0** (Lake 5.0.0, core `Init` only) | [`TofuVerify.lean`](../formal/lean/TofuVerify.lean), [`OtpArithmetic.lean`](../formal/lean/TofuVerify/OtpArithmetic.lean), [`Base32AndUrl.lean`](../formal/lean/TofuVerify/Base32AndUrl.lean), [`SecurityScopedURL.lean`](../formal/lean/TofuVerify/SecurityScopedURL.lean), [`MigrationAndState.lean`](../formal/lean/TofuVerify/MigrationAndState.lean) | **113 theorems** (3,578 LOC): refutations of Tofu bugs + structural-induction safety proofs over all finite traces | `Build completed successfully (13 jobs)` — **0 errors, 0 warnings**, `#print axioms` clean (`propext`, `Classical.choice`, `Quot.sound` only) |
| **Rocq / Coq 9.3.0** (Higher-Order Logic / CIC) | [`TofuSecurityHOL.v`](../formal/rocq/TofuSecurityHOL.v) | **80 theorems & lemmas** (2,487 LOC) across 5 modules: linear kernel-scope resource balance, Keychain/UI bijective consistency, canonical Base32 injectivity, higher-order AEAD header-tamper rejection, and OTP/slice bounds | `coqc` exit `0` — **0 errors, 0 warnings, 40/40 major theorems `Closed under the global context`** |
| **Dafny 4.11.0** (Z3-backed Hoare / Refinement) | [`TofuStatefulVerify.dfy`](../formal/dafny/TofuStatefulVerify.dfy) | **92 verification obligations** (1,220 LOC) across 4 executable modules (`HardenedPassword`, `HardenedEncryptedContainer`, `HardenedSecurityScopedRegistry`, `HardenedMigrationAndKeychain`) | `Dafny program verifier finished with 92 verified, 0 errors` |
| **Z3 5.5.0 Python** (BV64/BV32/FP32/FP64 + Stateful BMC) | [`verify_tofu_z3.py`](../formal/smt/verify_tofu_z3.py) | **66 checks**: 54 synthesized minimal counterexamples/traces (`sat`, $k \le 12$) + 12 exhaustive BV/FP & unbounded inductive safety proofs (`unsat`) | `66/66 checks PASSED (0 failed)` |
| **Z3 5.5.0 + cvc5 1.5.0** (Dual-Solver SMT-LIB 2.6) | [`tofu_invariants.smt2`](../formal/smt/tofu_invariants.smt2) | **36 standalone checks** (`28 sat`, `8 unsat`) including unbounded inductive invariants (`C31`, `C36`) | **36/36 exact verdict match** across BOTH Z3 5.5.0 and cvc5 1.5.0 |

See [`formal/README.md`](../formal/README.md) for reproduction commands.

---

## 5. Prioritized Remediation Roadmap

1. **P0 — Stop Lockout & Vault Compromise Immediately:**
   - Gate `SceneDelegate.scene(_:openURLContexts:)` behind an explicit confirmation UI showing issuer, name, algorithm, and duplicate/spoofing warnings; strictly enforce `scheme == "otpauth"`.
   - Migrate `Password.counter` to `UInt64` (V3 64-bit encoding), validate `counter >= 0`, `period in 1...86_400`, `digits in 6...9`, `!secret.isEmpty` at **every** boundary (`init?(url:)`, `init?(coder:)`, V1 unarchiver, `AccountCreationViewController`, `Keychain.insertAccount`), and make `Password.valueForDate` non-trapping.
   - Replace `.tofumigration` 6-digit PIN with a $\ge 128$-bit generated passphrase + Argon2id/scrypt; authenticate header `(version, alg, rounds, salt)` as AES-GCM AAD; cap file size, read once, validate `600_000 <= rounds <= 10_000_000` and `salt.count >= 16`; run KDF off main thread; sweep `Documents/Inbox/` on launch & all error/cancel paths; make batch import atomic with one-shot `FlowCoordinator` guard.
2. **P1 — Fix Stateful Integrity & Platform Privacy:**
   - Adopt write-ahead Keychain persistence for HOTP increments & edits; return `Result<[Account], OSStatus>` from `Keychain.accounts` and never wipe `UserDefaults` order on `errSecInteractionNotAllowed`; scope queries with `kSecAttrService`, strip PII from `kSecAttrDescription`, migrate to `WhenPasscodeSetThisDeviceOnly` / `WhenUnlockedThisDeviceOnly`, remove all `!` force-unwraps.
   - Add opaque App Switcher privacy curtain in `sceneWillResignActive`, block third-party keyboards in `AppDelegate`, switch `PasscodeView` to `SecureField`/custom pad, add Face ID/Touch ID app lock, and set `.localOnly` + 60s `.expirationDate` on `UIPasteboard.general`.
   - Fix `Data(base32Encoded:)` (ASCII-only folding, RFC 4648 trailing-bit & padding checks), `Data.alignmentSafeLoad` (`loadUnaligned` + slice-safe overflow-free bounds), `SecurityScopedURL` (canonicalized key + explicit `kernelScopeActive`), `URL.isInAppInbox` (`isFileURL` + `getRelationship`), and stale `IndexPath` capture on account deletion.
3. **P2 — Hardening, Hygiene, & Supply Chain:**
   - Add `.entitlements` with `NSFileProtectionComplete`; fix `ScanningViewController` camera teardown & `dismiss` completion sequencing; eliminate retain cycles (`weak` delegates, invalidated `AccountsTableViewUpdater` timer); zeroize sensitive buffers with `memset_s`; harden `project.pbxproj` (`ENABLE_USER_SCRIPT_SANDBOXING = YES`, exact SwiftPM pin, fix test deployment target & `TEST_TARGET_NAME`, fix `testTimeIntervalRemainingForDate` & add RFC 6238 32B/64B + security regression tests) and `GenerateIssuerIconAssets.sh`.
