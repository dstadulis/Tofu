-- SPDX-License-Identifier: ISC
/-
  TofuVerify/MigrationAndState.lean

  Formal verification of Tofu's migration container (`EncryptedAccountContainer`),
  passcode entropy, Keychain CRUD + HOTP counter persistence, `AccountsViewController`
  stale `IndexPath` deletion race & locked `savedOrder` wipe, `ImportConfirmationView`
  deduplication & HOTP-counter equality bug, `FlowCoordinator` double-tap re-entrancy,
  and `Documents/Inbox/` file lifecycle.

  Models:
    * `Tofu/Models/ExternalDataInterop.swift`
    * `Tofu/Models/Keychain.swift`
    * `Tofu/Views/AccountCell.swift`
    * `Tofu/Controllers/AccountsViewController.swift`
    * `Tofu/Tofu Migration Import/ImportFlow.swift` & `ImportFlowViews.swift`
    * `Tofu/Controllers/FlowCoordinator.swift`
    * `Tofu/SceneDelegate.swift`

  All hardened stateful invariants are proved by structural induction over ALL
  finite operation traces `List HardenedTofuAction`.
-/

import TofuVerify.OtpArithmetic

namespace TofuVerify.MigrationAndState

open TofuVerify.OtpArithmetic

/-! ## 1. `EncryptedAccountContainer` Cryptography & Bounds (`ExternalDataInterop.swift`) -/

def MIN_PBKDF2_ROUNDS : Nat := 600000
def MAX_PBKDF2_ROUNDS : Nat := 10000000
def MIN_SALT_BYTES    : Nat := 16

structure TofuContainer where
  rounds              : Int
  salt                : List Nat
  algorithmKeyPresent : Bool
  algorithmRaw        : Int
  deriving DecidableEq, Repr

/-- Acceptance predicate of `EncryptedAccountContainer.init?(coder:)` (`ExternalDataInterop.swift:83-95`):
    checks ONLY `rounds > 0`, never bounds `rounds ≤ UInt32.max` or `rounds ≥ 600_000`,
    never checks `salt.count > 0`, and `decodeInteger` defaults missing `"algorithm"` to `0`. -/
abbrev tofuContainerDecodeAccepted (c : TofuContainer) : Prop :=
  c.rounds > 0 ∧
  (if c.algorithmKeyPresent then c.algorithmRaw = 0 else True)

/-- Runtime trap condition in `derivedPBKDF2Key` (`ExternalDataInterop.swift:134-136`):
    * `UInt32(rounds)` traps when `rounds > UInt32.max` (or `< 0`).
    * `saltBytes.baseAddress!` force-unwrap traps with null-pointer dereference when `salt = []`. -/
abbrev tofuContainerDecryptTraps (c : TofuContainer) : Prop :=
  ¬ isUInt32Int c.rounds ∨ c.salt.isEmpty = true

/-- Tofu's AES-GCM call (`ExternalDataInterop.swift:80, 112`) passes NO `authenticating:` AAD. -/
def tofuContainerAad (_ : TofuContainer) : List Nat := []

/-- **Refutation 1 (`rounds > UInt32.max` Runtime Trap)**:
    `rounds = 2^32 = 4294967296` passes `init?(coder:)` (`rounds > 0`), yet traps on `UInt32(rounds)`. -/
theorem refute_container_rounds_gt_uint32max_traps :
    ∃ c : TofuContainer,
      tofuContainerDecodeAccepted c ∧
      c.rounds > (UINT32_MAX : Int) ∧
      tofuContainerDecryptTraps c := by
  refine ⟨{ rounds := 4294967296
            salt := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
            algorithmKeyPresent := true
            algorithmRaw := 0 },
          by decide, by decide, by decide⟩

/-- **Refutation 2 (Empty `salt` Null-Pointer Dereference Trap)**:
    `salt = []` passes `init?(coder:)`, yet `saltBytes.baseAddress!` traps (or yields unsalted PBKDF2). -/
theorem refute_container_empty_salt_null_deref :
    ∃ c : TofuContainer,
      tofuContainerDecodeAccepted c ∧
      c.salt.isEmpty = true ∧
      tofuContainerDecryptTraps c := by
  refine ⟨{ rounds := 600000
            salt := []
            algorithmKeyPresent := true
            algorithmRaw := 0 },
          by decide, rfl, by decide⟩

/-- **Refutation 3 (`rounds = 1` KDF Downgrade by 600,000x)**:
    An attacker-crafted container with `rounds = 1` is accepted by `init?(coder:)`. -/
theorem refute_container_rounds_downgrade_to_1 :
    ∃ c : TofuContainer,
      tofuContainerDecodeAccepted c ∧
      c.rounds = 1 ∧
      c.rounds < (MIN_PBKDF2_ROUNDS : Int) := by
  refine ⟨{ rounds := 1
            salt := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
            algorithmKeyPresent := true
            algorithmRaw := 0 },
          by decide, rfl, by decide⟩

/-- **Refutation 4 (`rounds = UInt32.max` Unbounded CPU DoS & Missing Algorithm Default)**:
    `rounds = 4294967295` (`> 7158×` OWASP baseline) and absent `"algorithm"` key are accepted. -/
theorem refute_container_rounds_dos_and_missing_alg :
    ∃ c : TofuContainer,
      tofuContainerDecodeAccepted c ∧
      c.rounds = (UINT32_MAX : Int) ∧
      c.rounds > (MAX_PBKDF2_ROUNDS : Int) ∧
      c.algorithmKeyPresent = false := by
  refine ⟨{ rounds := 4294967295
            salt := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
            algorithmKeyPresent := false
            algorithmRaw := 99 },
          by decide, rfl, by decide, rfl⟩

/-- **Refutation 5 (6-Digit PIN Entropy `< 20` Bits vs Hardened Passphrase Space `> 128` Bits)**:
    `ImportFlow.swift:85` fixes `passcodeDigitCount = 6` (`10^6 = 1_000_000 < 2^20`),
    whereas a 12-char alphanumeric passphrase exceeds `2^71` and a 20-char printable ASCII
    passphrase exceeds `2^128` (over `10^30×` larger search space!). -/
theorem refute_passcode_entropy_weak_vs_hardened :
    10 ^ 6 < 2 ^ 20 ∧
    2 ^ 71 < 62 ^ 12 ∧
    2 ^ 128 < 95 ^ 20 ∧
    10 ^ 6 * 10 ^ 30 < 95 ^ 20 := by
  decide

/-- **Refutation 6 (Unauthenticated Container Header — Empty AAD)**:
    Distinct container headers (`rounds = 1` vs `rounds = 600_000`) produce identical empty AAD `[]`. -/
theorem refute_container_unauthenticated_header_malleability :
    ∃ c1 c2 : TofuContainer,
      c1.rounds ≠ c2.rounds ∧
      tofuContainerAad c1 = tofuContainerAad c2 := by
  refine ⟨{ rounds := 1, salt := [1], algorithmKeyPresent := true, algorithmRaw := 0 },
          { rounds := 600000, salt := [1], algorithmKeyPresent := true, algorithmRaw := 0 },
          by decide, rfl⟩

/-! ### Hardened Migration Container & Authenticated Header Binding -/

structure HardenedContainer where
  version      : Nat
  algorithmRaw : Nat
  rounds       : Nat
  salt         : List Nat
  hVersion     : version = 2
  hAlg         : algorithmRaw = 0
  hRoundsLo    : MIN_PBKDF2_ROUNDS ≤ rounds
  hRoundsHi    : rounds ≤ MAX_PBKDF2_ROUNDS
  hSaltLen     : MIN_SALT_BYTES ≤ salt.length

/-- Canonical injective AAD binding `(version, algorithm, rounds, salt.length, salt)` into AES-GCM. -/
def hardenedContainerAad (c : HardenedContainer) : List Nat :=
  c.version :: c.algorithmRaw :: c.rounds :: c.salt.length :: c.salt

/-- **Hardened Container Safety Theorem**:
    Every `HardenedContainer` has `rounds` strictly inside `[600_000, 10_000_000] ⊆ [1, UInt32.max]`
    (zero `UInt32` trap, zero downgrade, bounded CPU cost), non-empty salt (`≥ 16` bytes, zero
    null-pointer dereference), and non-empty AAD. -/
theorem hardened_container_zero_traps (c : HardenedContainer) :
    isUInt32Int (c.rounds : Int) ∧
    MIN_PBKDF2_ROUNDS ≤ c.rounds ∧
    c.rounds ≤ MAX_PBKDF2_ROUNDS ∧
    0 < c.salt.length ∧
    c.salt.isEmpty = false ∧
    0 < (hardenedContainerAad c).length := by
  have hlo := c.hRoundsLo
  have hhi := c.hRoundsHi
  have hsl := c.hSaltLen
  dsimp [MIN_PBKDF2_ROUNDS, MAX_PBKDF2_ROUNDS, MIN_SALT_BYTES] at hlo hhi hsl
  refine ⟨?_, c.hRoundsLo, c.hRoundsHi, by omega, ?_, ?_⟩
  · dsimp [isUInt32Int, UINT32_MAX]
    exact ⟨by omega, by omega⟩
  · cases hsalt : c.salt with
    | nil => rw [hsalt] at hsl; dsimp [List.length] at hsl; omega
    | cons _ _ => rfl
  · dsimp [hardenedContainerAad, List.length]
    omega

/-- **Hardened Container AAD Injectivity Theorem**:
    Modifying any header field (`version`, `algorithmRaw`, `rounds`, or `salt`) changes the
    AES-GCM AAD, causing authenticated decryption to fail on any header tampering. -/
theorem hardened_container_aad_injective (c1 c2 : HardenedContainer)
    (h : hardenedContainerAad c1 = hardenedContainerAad c2) :
    c1.version = c2.version ∧
    c1.algorithmRaw = c2.algorithmRaw ∧
    c1.rounds = c2.rounds ∧
    c1.salt = c2.salt := by
  dsimp [hardenedContainerAad] at h
  injection h with hv h1
  injection h1 with ha h2
  injection h2 with hr h3
  injection h3 with _ hs
  exact ⟨hv, ha, hr, hs⟩

/-! ## 2. Tofu's Vulnerable Stateful Keychain, HOTP, UI, Delete, & Migration Models -/

structure ImportAccount where
  uid     : Nat   -- cryptographic identity (issuer, name, secret, alg, digits, timeBased, period)
  counter : Nat
  deriving DecidableEq, Repr

/-- Exact model of `Account.isEqual` (`Account.swift:86-89`, `Password.swift:6-9`):
    compares `counter` as part of equality! -/
def tofuAccountEq (a b : ImportAccount) : Bool :=
  (a.uid == b.uid) && (a.counter == b.counter)

/-- Exact model of `ImportConfirmationView` deduplication (`ImportFlowViews.swift:186-190`):
    checks ONLY `existingAccounts`, never previously seen items in `incoming`, and uses `==`
    including mutable HOTP `counter`. -/
def tofuFilterImportable (existing incoming : List ImportAccount) : List ImportAccount :=
  incoming.filter (fun a => !(existing.any (fun e => tofuAccountEq e a)))

/-- **Refutation 7 (`ImportConfirmationView` Intra-Archive Duplicate Import Bug)**:
    Two identical accounts inside one `.tofumigration` archive BOTH pass `canImport = true`
    and are inserted twice into Keychain! -/
theorem refute_tofu_import_intra_archive_duplicate :
    let acct : ImportAccount := { uid := 1, counter := 0 }
    (tofuFilterImportable [] [acct, acct]).length = 2 := by
  dsimp
  decide

/-- **Refutation 8 (`ImportConfirmationView` HOTP-Counter Equality Bug)**:
    When the user already holds HOTP account `uid = 1` at `counter = 5`, importing an older
    backup containing the SAME account at `counter = 0` passes `canImport = true` because
    `Account.isEqual` includes `counter`, importing a stale rolled-back duplicate! -/
theorem refute_tofu_import_hotp_counter_equality_bug :
    let liveAcct  : ImportAccount := { uid := 1, counter := 5 }
    let staleAcct : ImportAccount := { uid := 1, counter := 0 }
    tofuFilterImportable [liveAcct] [staleAcct] = [staleAcct] := by
  dsimp
  decide

/-! ### Tofu's Keychain + UI + HOTP + Stale-`IndexPath` Delete State Machine -/

structure TofuUiAccount where
  uid           : Nat
  counter       : Nat
  persistentRef : Option Nat
  deriving DecidableEq, Repr

structure TofuKcEntry where
  ref     : Nat
  uid     : Nat
  counter : Nat
  deriving DecidableEq, Repr

def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetOpt xs n

def listSetAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSetAt xs n v

def listRemoveAt {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, n + 1 => x :: listRemoveAt xs n

def tofuKcUpdate (r newCounter : Nat) : List TofuKcEntry → List TofuKcEntry
  | [] => []
  | e :: es =>
      if e.ref = r then { e with counter := newCounter } :: es
      else e :: tofuKcUpdate r newCounter es

def tofuKcDelete (r : Nat) : List TofuKcEntry → List TofuKcEntry
  | [] => []
  | e :: es =>
      if e.ref = r then es else e :: tofuKcDelete r es

structure TofuUiKcState where
  keychain            : List TofuKcEntry
  uiAccounts          : List TofuUiAccount
  savedOrder          : List Nat
  pendingDeleteRow    : Option Nat
  pendingIntendedUid  : Option Nat
  nilRefTrap          : Bool
  oobTrap             : Bool
  wrongAccountDeleted : Bool
  deriving DecidableEq, Repr

inductive TofuUiKcAction where
  | hotpNextAt (row : Nat) (kcOk : Bool)
  | updateUnpersisted (acct : TofuUiAccount)
  | deleteUnpersisted (acct : TofuUiAccount)
  | beginDeleteAt (row : Nat)
  | removeRowDirect (row : Nat)
  | confirmPendingDelete
  | viewDidLoadWhenLocked
  deriving DecidableEq, Repr

/-- Exact model of `AccountCell.didPressButton` (`AccountCell.swift:216-219`),
    `Keychain.updateAccount`/`deleteAccount` (`Keychain.swift:94-114`),
    and `AccountsViewController` delete confirmation & `viewDidLoad` (`AccountsViewController.swift:20-27, 199-226`). -/
def tofuUiKcStep (s : TofuUiKcState) (act : TofuUiKcAction) : TofuUiKcState :=
  match act with
  | .hotpNextAt row kcOk =>
      match listGetOpt s.uiAccounts row with
      | none => { s with oobTrap := true }
      | some a =>
          -- BUG (`AccountCell.swift:217`): mutates UI memory BEFORE calling Keychain!
          let a' := { a with counter := a.counter + 1 }
          let ui' := listSetAt s.uiAccounts row a'
          match a'.persistentRef with
          | none =>
              -- BUG (`Keychain.swift:98`): `account.persistentRef!` force-unwrap traps!
              { s with uiAccounts := ui', nilRefTrap := true }
          | some r =>
              match kcOk with
              | true  => { s with uiAccounts := ui', keychain := tofuKcUpdate r a'.counter s.keychain }
              | false => { s with uiAccounts := ui' } -- DESYNC: UI has counter+1, Keychain keeps counter!
  | .updateUnpersisted a =>
      match a.persistentRef with
      | none   => { s with nilRefTrap := true }
      | some _ => s
  | .deleteUnpersisted a =>
      match a.persistentRef with
      | none   => { s with nilRefTrap := true }
      | some _ => s
  | .beginDeleteAt row =>
      -- BUG (`AccountsViewController.swift:199-201`): captures mutable `indexPath.row`!
      match listGetOpt s.uiAccounts row with
      | none   => s
      | some a => { s with pendingDeleteRow := some row, pendingIntendedUid := some a.uid }
  | .removeRowDirect row =>
      match listGetOpt s.uiAccounts row with
      | none => s
      | some a =>
          let kc' := match a.persistentRef with
                     | some r => tofuKcDelete r s.keychain
                     | none   => s.keychain
          { s with uiAccounts := listRemoveAt s.uiAccounts row, keychain := kc' }
  | .confirmPendingDelete =>
      match s.pendingDeleteRow with
      | none => s
      | some row =>
          match listGetOpt s.uiAccounts row with
          | none =>
              -- BUG (`AccountsViewController.swift:213`): `self.accounts[indexPath.row]` traps OOB!
              { s with pendingDeleteRow := none, pendingIntendedUid := none, oobTrap := true }
          | some a =>
              let wrong := match s.pendingIntendedUid with
                           | some targetUid => decide (a.uid ≠ targetUid)
                           | none => false
              match a.persistentRef with
              | none =>
                  { s with pendingDeleteRow := none, pendingIntendedUid := none,
                           nilRefTrap := true, wrongAccountDeleted := s.wrongAccountDeleted || wrong }
              | some r =>
                  { s with
                    uiAccounts := listRemoveAt s.uiAccounts row
                    keychain := tofuKcDelete r s.keychain
                    pendingDeleteRow := none
                    pendingIntendedUid := none
                    wrongAccountDeleted := s.wrongAccountDeleted || wrong }
  | .viewDidLoadWhenLocked =>
      -- BUG (`Keychain.swift:74`, `AccountsViewController.swift:20-27`):
      -- Keychain error returns `[]`, then `persistAccountOrder()` wipes `UserDefaults`!
      { s with uiAccounts := [], savedOrder := [] }

def runTofuUiKcTrace : TofuUiKcState → List TofuUiKcAction → TofuUiKcState
  | s, [] => s
  | s, a :: rest => runTofuUiKcTrace (tofuUiKcStep s a) rest

def sampleSynced3State : TofuUiKcState :=
  { keychain := [{ ref := 10, uid := 1, counter := 0 },
                 { ref := 20, uid := 2, counter := 0 },
                 { ref := 30, uid := 3, counter := 0 }]
    uiAccounts := [{ uid := 1, counter := 0, persistentRef := some 10 },
                   { uid := 2, counter := 0, persistentRef := some 20 },
                   { uid := 3, counter := 0, persistentRef := some 30 }]
    savedOrder := [10, 20, 30]
    pendingDeleteRow := none
    pendingIntendedUid := none
    nilRefTrap := false
    oobTrap := false
    wrongAccountDeleted := false }

/-- **Refutation 9 (Keychain–UI HOTP Counter Desynchronization on Failed `updateAccount`)**:
    Tapping `NEXT` when Keychain update fails leaves UI at `counter = 1` while Keychain
    retains `counter = 0`. -/
theorem refute_tofu_hotp_desync_on_failed_update :
    let final := runTofuUiKcTrace sampleSynced3State [.hotpNextAt 0 false]
    (listGetOpt final.uiAccounts 0).map (·.counter) = some 1 ∧
    (listGetOpt final.keychain 0).map (·.counter) = some 0 := by
  dsimp
  decide

/-- **Refutation 10 (`persistentRef = none` Force-Unwrap Trap on Update & Delete)**:
    Both `Keychain.updateAccount` and `Keychain.deleteAccount` trap when `persistentRef = nil`. -/
theorem refute_tofu_persistentRef_none_traps :
    let unpersisted : TofuUiAccount := { uid := 99, counter := 0, persistentRef := none }
    (tofuUiKcStep sampleSynced3State (.updateUnpersisted unpersisted)).nilRefTrap = true ∧
    (tofuUiKcStep sampleSynced3State (.deleteUnpersisted unpersisted)).nilRefTrap = true := by
  dsimp
  decide

/-- **Refutation 11 (`AccountsViewController` Stale `IndexPath` Deletion Race — Wrong Account Deleted)**:
    On `[uid=1, uid=2, uid=3]`, initiating delete on row 1 (`uid=2`), shifting row 0 (`uid=1`) out,
    and confirming the stale `IndexPath(row: 1)` deletes **`uid=3`** (wrong account!) while `uid=2`
    survives. -/
theorem refute_tofu_stale_indexpath_deletes_wrong_account :
    let final := runTofuUiKcTrace sampleSynced3State
                   [.beginDeleteAt 1, .removeRowDirect 0, .confirmPendingDelete]
    final.wrongAccountDeleted = true ∧
    final.uiAccounts.map (·.uid) = [2] ∧
    final.keychain.map (·.uid) = [2] := by
  dsimp
  decide

/-- **Refutation 12 (`AccountsViewController` Stale `IndexPath` Out-of-Bounds Trap)**:
    On a 2-element list `[uid=1, uid=2]`, initiating delete on row 1, shifting row 0 out,
    and confirming stale row 1 crashes with an out-of-bounds index trap. -/
theorem refute_tofu_stale_indexpath_oob_crash :
    let init2 : TofuUiKcState :=
      { sampleSynced3State with
        keychain := [{ ref := 10, uid := 1, counter := 0 },
                     { ref := 20, uid := 2, counter := 0 }]
        uiAccounts := [{ uid := 1, counter := 0, persistentRef := some 10 },
                       { uid := 2, counter := 0, persistentRef := some 20 }]
        savedOrder := [10, 20] }
    (runTofuUiKcTrace init2
      [.beginDeleteAt 1, .removeRowDirect 0, .confirmPendingDelete]).oobTrap = true := by
  dsimp
  decide

/-- **Refutation 13 (Device-Locked `viewDidLoad` Wipes `UserDefaults` Account Order)**:
    When Keychain returns `[]` due to device lock, `persistAccountOrder()` overwrites
    `savedOrder` (`[10, 20, 30]`) with `[]`. -/
theorem refute_tofu_locked_viewDidLoad_wipes_order :
    (tofuUiKcStep sampleSynced3State .viewDidLoadWhenLocked).savedOrder = [] ∧
    sampleSynced3State.savedOrder = [10, 20, 30] := by
  decide

/-! ### Tofu's `MigrationImportFlow` + `FlowCoordinator` + Inbox File Lifecycle -/

inductive TofuFlowStep where
  | idle
  | collectPasscode
  | confirmImport
  | dismissing
  deriving DecidableEq, Repr

structure TofuMigrationState where
  inboxFileExists       : Bool
  flowStep              : TofuFlowStep
  completionExecutions  : Nat
  orphanedKeychainItems : Nat
  lostAccounts          : Nat
  deriving DecidableEq, Repr

inductive TofuMigrationAction where
  | openValidInbox
  | openInvalidInbox
  | passcodeConfirm
  | tapImportConfirm (partialFailureCount : Nat)
  | abruptDismissOrCrash
  deriving DecidableEq, Repr

def initTofuMigrationState : TofuMigrationState :=
  { inboxFileExists := false
    flowStep := .idle
    completionExecutions := 0
    orphanedKeychainItems := 0
    lostAccounts := 0 }

/-- Exact model of `SceneDelegate.handleOpeningOfMigrationArchive` (`SceneDelegate.swift:64-81`),
    `MigrationImportController.presentImport` (`ImportFlow.swift:16-27`), and
    `FlowCoordinator.handleStepCompletionAction` (`FlowCoordinator.swift:54-63`). -/
def tofuMigrationStep (s : TofuMigrationState) (act : TofuMigrationAction) : TofuMigrationState :=
  match act with
  | .openValidInbox =>
      -- File sits in `Documents/Inbox/` throughout the entire modal flow!
      { s with inboxFileExists := true, flowStep := .collectPasscode }
  | .openInvalidInbox =>
      -- BUG (`SceneDelegate.swift:67-76`): early return on invalid archive NEVER removes Inbox file!
      { s with inboxFileExists := true, flowStep := .idle }
  | .passcodeConfirm =>
      match s.flowStep with
      | .collectPasscode => { s with flowStep := .confirmImport }
      | _ => s
  | .tapImportConfirm failCount =>
      match s.flowStep with
      | .confirmImport =>
          -- Deletes Inbox BEFORE `createAccounts`, then begins async animated dismiss!
          { s with
            inboxFileExists := false
            flowStep := .dismissing
            completionExecutions := s.completionExecutions + 1
            lostAccounts := s.lostAccounts + failCount }
      | .dismissing =>
          -- BUG (`FlowCoordinator.swift:54-60`): no one-shot guard; second tap during
          -- dismiss animation fires `completionHandler` AGAIN → duplicate/orphaned Keychain items!
          { s with
            completionExecutions := s.completionExecutions + 1
            orphanedKeychainItems := s.orphanedKeychainItems + 1 }
      | _ => s
  | .abruptDismissOrCrash =>
      -- BUG (`ImportFlow.swift:18-20`): cleanup lives ONLY in `completionHandler`;
      -- crash / watchdog kill leaves `.tofumigration` permanently stranded in `Documents/Inbox/`!
      { s with flowStep := .idle }

def runTofuMigrationTrace : TofuMigrationState → List TofuMigrationAction → TofuMigrationState
  | s, [] => s
  | s, a :: rest => runTofuMigrationTrace (tofuMigrationStep s a) rest

/-- **Refutation 14 (Inbox `.tofumigration` Secret Persistence on Crash & Invalid Archive)**:
    Both abrupt crash during passcode entry AND opening an invalid `.tofumigration` archive
    return to `.idle` while leaving `inboxFileExists = true`. -/
theorem refute_tofu_inbox_persists_on_crash_and_invalid :
    let afterCrash := runTofuMigrationTrace initTofuMigrationState
                        [.openValidInbox, .abruptDismissOrCrash]
    let afterInvalid := runTofuMigrationTrace initTofuMigrationState [.openInvalidInbox]
    (afterCrash.flowStep = .idle ∧ afterCrash.inboxFileExists = true) ∧
    (afterInvalid.flowStep = .idle ∧ afterInvalid.inboxFileExists = true) := by
  dsimp
  decide

/-- **Refutation 15 (`FlowCoordinator` Double-Tap Re-Entrancy & Premature Inbox Deletion)**:
    Double-tapping Import during animated dismissal fires `completionHandler` twice
    (`completionExecutions = 2`) causing orphaned Keychain items; partial Keychain failure
    after premature Inbox deletion loses accounts permanently. -/
theorem refute_tofu_flow_reentrancy_and_data_loss :
    let afterDoubleTap := runTofuMigrationTrace initTofuMigrationState
                            [.openValidInbox, .passcodeConfirm,
                             .tapImportConfirm 0, .tapImportConfirm 0]
    let afterPartialFail := runTofuMigrationTrace initTofuMigrationState
                              [.openValidInbox, .passcodeConfirm, .tapImportConfirm 2]
    (afterDoubleTap.completionExecutions = 2 ∧ afterDoubleTap.orphanedKeychainItems = 1) ∧
    (afterPartialFail.inboxFileExists = false ∧ afterPartialFail.lostAccounts = 2) := by
  dsimp
  decide

/-! ## 3. Hardened Atomic State Machine & Structural Induction Over ALL Traces -/

/-- Hardened persisted account: `ref : Nat` is non-optional by type (nil-ref crash impossible!). -/
structure HardenedAccount where
  ref     : Nat
  uid     : Nat
  counter : Nat
  deriving DecidableEq, Repr

def hasUid (uid : Nat) : List HardenedAccount → Bool
  | [] => false
  | a :: as => (a.uid == uid) || hasUid uid as

def NoUidDuplicates : List HardenedAccount → Prop
  | [] => True
  | a :: as => hasUid a.uid as = false ∧ NoUidDuplicates as

def AllCountersBounded : List HardenedAccount → Prop
  | [] => True
  | a :: as => a.counter ≤ UINT64_MAX ∧ AllCountersBounded as

def removeByRef (targetRef : Nat) : List HardenedAccount → List HardenedAccount
  | [] => []
  | a :: as =>
      if a.ref = targetRef then removeByRef targetRef as
      else a :: removeByRef targetRef as

def updateCounterByRef (targetRef : Nat) : List HardenedAccount → List HardenedAccount
  | [] => []
  | a :: as =>
      if a.ref = targetRef then
        let nextC := if a.counter < UINT64_MAX then a.counter + 1 else a.counter
        { a with counter := nextC } :: updateCounterByRef targetRef as
      else
        a :: updateCounterByRef targetRef as

/-- Hardened batch deduplication & insertion:
    deduplicates against BOTH existing Keychain accounts AND earlier items in the same archive,
    comparing ONLY cryptographic identity `uid` (ignoring ephemeral HOTP `counter`)! -/
def hardenedInsertBatch :
    List HardenedAccount → Nat → List ImportAccount → List HardenedAccount × Nat
  | acc, nr, [] => (acc, nr)
  | acc, nr, inc :: rest =>
      match hasUid inc.uid acc with
      | true  => hardenedInsertBatch acc nr rest
      | false =>
          let newAcct : HardenedAccount :=
            { ref := nr
              uid := inc.uid
              counter := if inc.counter ≤ UINT64_MAX then inc.counter else UINT64_MAX }
          hardenedInsertBatch (newAcct :: acc) (nr + 1) rest

/-! ### Helper Invariant Lemmas -/

theorem hasUid_removeByRef_false (targetRef u : Nat) (xs : List HardenedAccount)
    (h : hasUid u xs = false) :
    hasUid u (removeByRef targetRef xs) = false := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    dsimp [hasUid] at h
    cases hEq : (a.uid == u) with
    | true => rw [hEq] at h; cases h
    | false =>
      rw [hEq] at h
      simp only [Bool.false_or] at h
      dsimp [removeByRef]
      split
      · exact ih h
      · dsimp [hasUid]
        rw [hEq]
        exact ih h

theorem noUidDuplicates_removeByRef (targetRef : Nat) (xs : List HardenedAccount)
    (h : NoUidDuplicates xs) :
    NoUidDuplicates (removeByRef targetRef xs) := by
  induction xs with
  | nil => trivial
  | cons a as ih =>
    dsimp [NoUidDuplicates] at h
    dsimp [removeByRef]
    split
    · exact ih h.2
    · dsimp [NoUidDuplicates]
      exact ⟨hasUid_removeByRef_false targetRef a.uid as h.1, ih h.2⟩

theorem allCountersBounded_removeByRef (targetRef : Nat) (xs : List HardenedAccount)
    (h : AllCountersBounded xs) :
    AllCountersBounded (removeByRef targetRef xs) := by
  induction xs with
  | nil => trivial
  | cons a as ih =>
    dsimp [AllCountersBounded] at h
    dsimp [removeByRef]
    split
    · exact ih h.2
    · exact ⟨h.1, ih h.2⟩

/-- Deleting `targetRef` NEVER deletes any account with `a.ref ≠ targetRef`. -/
theorem removeByRef_preserves_other_refs (targetRef : Nat) (xs : List HardenedAccount)
    (a : HardenedAccount) (hmem : a ∈ xs) (hne : a.ref ≠ targetRef) :
    a ∈ removeByRef targetRef xs := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.mem_cons] at hmem
    dsimp [removeByRef]
    cases hmem with
    | inl heq =>
      subst heq
      split
      · rename_i href
        exact False.elim (hne href)
      · simp
    | inr htail =>
      split
      · exact ih htail
      · simp [ih htail]

theorem hasUid_updateCounterByRef (targetRef u : Nat) (xs : List HardenedAccount) :
    hasUid u (updateCounterByRef targetRef xs) = hasUid u xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    dsimp [updateCounterByRef]
    split
    · dsimp [hasUid]
      rw [ih]
    · dsimp [hasUid]
      rw [ih]

theorem noUidDuplicates_updateCounterByRef (targetRef : Nat) (xs : List HardenedAccount)
    (h : NoUidDuplicates xs) :
    NoUidDuplicates (updateCounterByRef targetRef xs) := by
  induction xs with
  | nil => trivial
  | cons a as ih =>
    dsimp [NoUidDuplicates] at h
    dsimp [updateCounterByRef]
    split
    · dsimp [NoUidDuplicates]
      rw [hasUid_updateCounterByRef]
      exact ⟨h.1, ih h.2⟩
    · dsimp [NoUidDuplicates]
      rw [hasUid_updateCounterByRef]
      exact ⟨h.1, ih h.2⟩

theorem allCountersBounded_updateCounterByRef (targetRef : Nat) (xs : List HardenedAccount)
    (h : AllCountersBounded xs) :
    AllCountersBounded (updateCounterByRef targetRef xs) := by
  induction xs with
  | nil => trivial
  | cons a as ih =>
    dsimp [AllCountersBounded] at h
    dsimp [updateCounterByRef]
    split
    · dsimp [AllCountersBounded]
      refine ⟨?_, ih h.2⟩
      split
      · omega
      · exact h.1
    · exact ⟨h.1, ih h.2⟩

theorem hardenedInsertBatch_preserves_invariants (incoming : List ImportAccount) :
    ∀ (acc : List HardenedAccount) (nr : Nat),
      NoUidDuplicates acc →
      AllCountersBounded acc →
      NoUidDuplicates (hardenedInsertBatch acc nr incoming).1 ∧
      AllCountersBounded (hardenedInsertBatch acc nr incoming).1 := by
  induction incoming with
  | nil =>
    intro acc nr hdup hcnt
    exact ⟨hdup, hcnt⟩
  | cons inc rest ih =>
    intro acc nr hdup hcnt
    dsimp [hardenedInsertBatch]
    cases hu : hasUid inc.uid acc with
    | true =>
      dsimp
      exact ih acc nr hdup hcnt
    | false =>
      dsimp
      have hcntNew : (if inc.counter ≤ UINT64_MAX then inc.counter else UINT64_MAX) ≤ UINT64_MAX := by
        split <;> omega
      exact ih _ (nr + 1) ⟨hu, hdup⟩ ⟨hcntNew, hcnt⟩

/-! ### Hardened End-to-End Application State Machine -/

structure HardenedTofuState where
  keychain            : List HardenedAccount
  uiAccounts          : List HardenedAccount
  savedOrder          : List Nat
  nextRef             : Nat
  pendingDeleteRef    : Option Nat
  inboxFilePresent    : Bool
  importFlowActive    : Bool
  importCompletedOnce : Bool
  completionCount     : Nat
  deriving DecidableEq, Repr

inductive HardenedTofuAction where
  | createAccount (inc : ImportAccount) (kcOk : Bool)
  | hotpNext (targetRef : Nat) (kcOk : Bool)
  | beginDelete (targetRef : Nat)
  | confirmDelete (kcOk : Bool)
  | loadWhenLocked
  | openInboxArchive (valid : Bool)
  | confirmImport (incoming : List ImportAccount) (allKcOk : Bool)
  | cancelOrCrash
  deriving DecidableEq, Repr

def initHardenedTofuState : HardenedTofuState :=
  { keychain := []
    uiAccounts := []
    savedOrder := []
    nextRef := 0
    pendingDeleteRef := none
    inboxFilePresent := false
    importFlowActive := false
    importCompletedOnce := false
    completionCount := 0 }

/-- Hardened transactional step function:
    1. Keychain mutations succeed BEFORE committing in-memory UI state (zero HOTP desync).
    2. Delete binds immutable `persistentRef`, never mutable `IndexPath.row` (zero wrong-delete/OOB).
    3. `loadWhenLocked` distinguishes Keychain lock errors from empty Keychain (preserves `savedOrder`).
    4. `openInboxArchive` immediately stages & deletes the Inbox file regardless of validity.
    5. `confirmImport` is one-shot idempotent (`importCompletedOnce`), deduplicates by cryptographic
       `uid` (ignoring HOTP `counter`) across both existing & intra-archive items, and rolls back
       atomically on Keychain failure. -/
def hardenedTofuStep (s : HardenedTofuState) (act : HardenedTofuAction) : HardenedTofuState :=
  match act with
  | .createAccount inc kcOk =>
      match kcOk, hasUid inc.uid s.keychain with
      | true, false =>
          let newAcct : HardenedAccount :=
            { ref := s.nextRef
              uid := inc.uid
              counter := if inc.counter ≤ UINT64_MAX then inc.counter else UINT64_MAX }
          let kc' := newAcct :: s.keychain
          { s with
            keychain := kc'
            uiAccounts := kc'
            savedOrder := s.nextRef :: s.savedOrder
            nextRef := s.nextRef + 1 }
      | _, _ => s
  | .hotpNext targetRef kcOk =>
      match kcOk with
      | true =>
          let kc' := updateCounterByRef targetRef s.keychain
          { s with keychain := kc', uiAccounts := kc' }
      | false =>
          -- Persist-first discipline: on Keychain failure, neither Keychain nor UI mutates!
          s
  | .beginDelete targetRef =>
      { s with pendingDeleteRef := some targetRef }
  | .confirmDelete kcOk =>
      match s.pendingDeleteRef, kcOk with
      | some targetRef, true =>
          let kc' := removeByRef targetRef s.keychain
          { s with
            keychain := kc'
            uiAccounts := kc'
            savedOrder := s.savedOrder.filter (fun r => !(r == targetRef))
            pendingDeleteRef := none }
      | _, _ =>
          { s with pendingDeleteRef := none }
  | .loadWhenLocked =>
      -- Keychain error returns `.failure(.interactionNotAllowed)` → preserve `savedOrder`!
      s
  | .openInboxArchive valid =>
      -- Immediately copies bytes & deletes Inbox file (`inboxFilePresent := false`) BEFORE UI/error!
      match s.importFlowActive, valid with
      | false, true =>
          { s with
            inboxFilePresent := false
            importFlowActive := true
            importCompletedOnce := false
            completionCount := 0 }
      | _, _ =>
          { s with inboxFilePresent := false }
  | .confirmImport incoming allKcOk =>
      -- One-shot idempotency latch: ignores double-tap re-entrancy!
      match s.importFlowActive, s.importCompletedOnce with
      | true, false =>
          match allKcOk with
          | true =>
              let res := hardenedInsertBatch s.keychain s.nextRef incoming
              { s with
                keychain := res.1
                uiAccounts := res.1
                savedOrder := res.1.map (·.ref)
                nextRef := res.2
                inboxFilePresent := false
                importFlowActive := false
                importCompletedOnce := true
                completionCount := s.completionCount + 1 }
          | false =>
              -- Atomic rollback on Keychain failure: Keychain & UI unchanged!
              { s with
                inboxFilePresent := false
                importFlowActive := false
                importCompletedOnce := true
                completionCount := s.completionCount + 1 }
      | _, _ => s
  | .cancelOrCrash =>
      { s with
        inboxFilePresent := false
        importFlowActive := false
        pendingDeleteRef := none }

def runHardenedTofuTrace : HardenedTofuState → List HardenedTofuAction → HardenedTofuState
  | s, [] => s
  | s, a :: rest => runHardenedTofuTrace (hardenedTofuStep s a) rest

/-- Master Safety & Atomicity Invariant for `HardenedTofuState`. -/
def HardenedTofuInv (s : HardenedTofuState) : Prop :=
  s.uiAccounts = s.keychain ∧
  s.inboxFilePresent = false ∧
  s.completionCount ≤ 1 ∧
  (s.importCompletedOnce = false → s.completionCount = 0) ∧
  NoUidDuplicates s.keychain ∧
  AllCountersBounded s.keychain

theorem initHardenedTofuState_inv : HardenedTofuInv initHardenedTofuState := by
  dsimp [HardenedTofuInv, initHardenedTofuState, NoUidDuplicates, AllCountersBounded]
  exact ⟨rfl, rfl, by omega, fun _ => rfl, trivial, trivial⟩

/-- Single-step invariant preservation across ALL 8 hardened action types. -/
theorem hardenedTofuStep_preserves_inv (s : HardenedTofuState) (act : HardenedTofuAction)
    (hinv : HardenedTofuInv s) :
    HardenedTofuInv (hardenedTofuStep s act) := by
  dsimp [HardenedTofuInv] at hinv ⊢
  have ⟨hsync, hinbox, hcompLe, hcompZero, hnodup, hbounds⟩ := hinv
  cases act with
  | createAccount inc kcOk =>
    dsimp [hardenedTofuStep]
    cases kcOk with
    | false => exact ⟨hsync, hinbox, hcompLe, hcompZero, hnodup, hbounds⟩
    | true =>
      cases hu : hasUid inc.uid s.keychain with
      | true => exact ⟨hsync, hinbox, hcompLe, hcompZero, hnodup, hbounds⟩
      | false =>
        dsimp
        have hcntNew : (if inc.counter ≤ UINT64_MAX then inc.counter else UINT64_MAX) ≤ UINT64_MAX := by
          split <;> omega
        exact ⟨rfl, hinbox, hcompLe, hcompZero, ⟨hu, hnodup⟩, ⟨hcntNew, hbounds⟩⟩
  | hotpNext targetRef kcOk =>
    dsimp [hardenedTofuStep]
    cases kcOk with
    | false => exact ⟨hsync, hinbox, hcompLe, hcompZero, hnodup, hbounds⟩
    | true =>
      dsimp
      exact ⟨rfl, hinbox, hcompLe, hcompZero,
             noUidDuplicates_updateCounterByRef targetRef s.keychain hnodup,
             allCountersBounded_updateCounterByRef targetRef s.keychain hbounds⟩
  | beginDelete targetRef =>
    dsimp [hardenedTofuStep]
    exact ⟨hsync, hinbox, hcompLe, hcompZero, hnodup, hbounds⟩
  | confirmDelete kcOk =>
    dsimp [hardenedTofuStep]
    cases s.pendingDeleteRef with
    | none => exact ⟨hsync, hinbox, hcompLe, hcompZero, hnodup, hbounds⟩
    | some targetRef =>
      cases kcOk with
      | false => exact ⟨hsync, hinbox, hcompLe, hcompZero, hnodup, hbounds⟩
      | true =>
        dsimp
        exact ⟨rfl, hinbox, hcompLe, hcompZero,
               noUidDuplicates_removeByRef targetRef s.keychain hnodup,
               allCountersBounded_removeByRef targetRef s.keychain hbounds⟩
  | loadWhenLocked =>
    dsimp [hardenedTofuStep]
    exact ⟨hsync, hinbox, hcompLe, hcompZero, hnodup, hbounds⟩
  | openInboxArchive valid =>
    dsimp [hardenedTofuStep]
    cases s.importFlowActive with
    | true =>
      dsimp
      exact ⟨hsync, rfl, hcompLe, hcompZero, hnodup, hbounds⟩
    | false =>
      cases valid with
      | false =>
        dsimp
        exact ⟨hsync, rfl, hcompLe, hcompZero, hnodup, hbounds⟩
      | true =>
        dsimp
        exact ⟨hsync, rfl, by omega, fun _ => rfl, hnodup, hbounds⟩
  | confirmImport incoming allKcOk =>
    dsimp [hardenedTofuStep]
    cases s.importFlowActive with
    | false => exact ⟨hsync, hinbox, hcompLe, hcompZero, hnodup, hbounds⟩
    | true =>
      cases hc : s.importCompletedOnce with
      | true =>
        dsimp
        exact ⟨hsync, hinbox, hcompLe, (fun h => by simp only [hc] at h; cases h), hnodup, hbounds⟩
      | false =>
        have hzero : s.completionCount = 0 := hcompZero hc
        cases allKcOk with
        | false =>
          dsimp
          exact ⟨hsync, rfl, by omega, (fun h => by cases h), hnodup, hbounds⟩
        | true =>
          dsimp
          have hbatch := hardenedInsertBatch_preserves_invariants incoming s.keychain s.nextRef hnodup hbounds
          exact ⟨rfl, rfl, by omega, (fun h => by cases h), hbatch.1, hbatch.2⟩
  | cancelOrCrash =>
    dsimp [hardenedTofuStep]
    exact ⟨hsync, rfl, hcompLe, hcompZero, hnodup, hbounds⟩

theorem hardenedTofuTrace_preserves_inv (trace : List HardenedTofuAction) :
    ∀ s : HardenedTofuState,
      HardenedTofuInv s →
      HardenedTofuInv (runHardenedTofuTrace s trace) := by
  induction trace with
  | nil => intro s hinv; exact hinv
  | cons act rest ih =>
    intro s hinv
    dsimp [runHardenedTofuTrace]
    exact ih (hardenedTofuStep s act) (hardenedTofuStep_preserves_inv s act hinv)

/-- **Master Trace Theorem (ALL Finite Traces `List HardenedTofuAction`)**:
    For EVERY finite trace of account creation, HOTP increments (succeeding or failing),
    ref-bound deletions, locked launches, Inbox archive opens, batch imports (with retries/
    double-taps/rollbacks), and abrupt cancellations/crashes:
      1. `uiAccounts = keychain` (strict Keychain–UI & HOTP counter synchronization),
      2. `inboxFilePresent = false` (Inbox secret archives are NEVER stranded),
      3. `completionCount ≤ 1` (one-shot idempotency — zero double-tap re-entrancy),
      4. `NoUidDuplicates keychain` (zero intra-archive or HOTP-rollback duplicates),
      5. `AllCountersBounded keychain` (all counters valid `UInt64`, zero traps). -/
theorem hardened_tofu_all_traces_safe (trace : List HardenedTofuAction) :
    HardenedTofuInv (runHardenedTofuTrace initHardenedTofuState trace) :=
  hardenedTofuTrace_preserves_inv trace initHardenedTofuState initHardenedTofuState_inv

/-- **Corollary 1**: UI and Keychain (including every HOTP counter) never desynchronize. -/
theorem hardened_ui_keychain_always_synced (trace : List HardenedTofuAction) :
    (runHardenedTofuTrace initHardenedTofuState trace).uiAccounts =
    (runHardenedTofuTrace initHardenedTofuState trace).keychain :=
  (hardened_tofu_all_traces_safe trace).1

/-- **Corollary 2**: Inbox `.tofumigration` files are never left stranded after any trace. -/
theorem hardened_inbox_never_stranded (trace : List HardenedTofuAction) :
    (runHardenedTofuTrace initHardenedTofuState trace).inboxFilePresent = false :=
  (hardened_tofu_all_traces_safe trace).2.1

/-- **Corollary 3**: `FlowCoordinator` completion executes at most once per import flow. -/
theorem hardened_completion_at_most_once (trace : List HardenedTofuAction) :
    (runHardenedTofuTrace initHardenedTofuState trace).completionCount ≤ 1 :=
  (hardened_tofu_all_traces_safe trace).2.2.1

/-- **Corollary 4**: No duplicate cryptographic identities ever exist in Keychain (defeating
    both intra-archive duplication and stale HOTP-counter rollback duplication). -/
theorem hardened_no_identity_duplicates_ever (trace : List HardenedTofuAction) :
    NoUidDuplicates (runHardenedTofuTrace initHardenedTofuState trace).keychain :=
  (hardened_tofu_all_traces_safe trace).2.2.2.2.1

/-- **Corollary 5**: Locked-device launch never wipes `savedOrder`. -/
theorem hardened_loadWhenLocked_preserves_savedOrder (s : HardenedTofuState) :
    (hardenedTofuStep s .loadWhenLocked).savedOrder = s.savedOrder :=
  rfl

/-- **Corollary 6**: Concrete check that hardened batch import blocks BOTH intra-archive
    duplicates and stale HOTP-counter duplicates, AND blocks double-tap re-entrancy! -/
theorem hardened_blocks_duplicates_and_double_tap :
    let acctLive  : ImportAccount := { uid := 1, counter := 5 }
    let acctStale : ImportAccount := { uid := 1, counter := 0 }
    let acctNew   : ImportAccount := { uid := 2, counter := 0 }
    let final := runHardenedTofuTrace initHardenedTofuState
      [ .createAccount acctLive true,
        .openInboxArchive true,
        .confirmImport [acctStale, acctNew, acctNew] true,
        .confirmImport [acctStale, acctNew, acctNew] true ]
    final.keychain.length = 2 ∧
    final.uiAccounts = final.keychain ∧
    final.completionCount = 1 ∧
    final.inboxFilePresent = false := by
  dsimp
  decide

end TofuVerify.MigrationAndState
