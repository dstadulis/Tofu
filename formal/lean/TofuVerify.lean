-- SPDX-License-Identifier: ISC
/-
  TofuVerify.lean

  Root library module for the Tofu iOS 2FA Authenticator formal verification suite
  in Lean 4 (`leanprover/lean4:v4.37.0`, core `Init` only — zero external
  dependencies, zero unproven obligations, custom postulates, or escape hatches).

  Modules:
    * `TofuVerify.OtpArithmetic`      — `Int64`/`Int32`/`UInt64` trap refutations,
                                        `alignmentSafeLoad` bounds, RFC 4226/6238
                                        dynamic truncation, totality & decimal formatting.
    * `TofuVerify.Base32AndUrl`       — Base32 non-injectivity & unbounded padding
                                        refutations, RFC 4648 canonical round-trip &
                                        injectivity, `otpauth://` parser differentials
                                        & hardened parser invariants.
    * `TofuVerify.SecurityScopedURL`  — Dual-refcount `(bookmarked, wrapped)` refutations,
                                        URL aliasing premature revoke, and all-traces
                                        linear resource induction for `HardenedScopeState`.
    * `TofuVerify.MigrationAndState`  — `EncryptedAccountContainer` bounds/salt/AAD/entropy,
                                        Keychain–UI HOTP desync, `persistentRef = none` traps,
                                        stale `IndexPath` delete race, `ImportConfirmationView`
                                        deduplication bugs, `FlowCoordinator` re-entrancy,
                                        Inbox lifecycle, and all-traces atomicity induction.
-/

import TofuVerify.OtpArithmetic
import TofuVerify.Base32AndUrl
import TofuVerify.SecurityScopedURL
import TofuVerify.MigrationAndState
