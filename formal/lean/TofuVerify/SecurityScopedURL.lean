-- SPDX-License-Identifier: ISC
/-
  TofuVerify/SecurityScopedURL.lean

  Formal verification of Tofu's `SecurityScopedURL` dual-refcount resource state
  machine (`Tofu/Models/SecurityScopedURL.swift:137-208`) versus a hardened
  canonicalized linear-resource state machine.

  Proves:
    1. Refutation 1 (2-step trace): Tofu calls `stopAccessingSecurityScopedResource()`
       when `activeKernelScope = false` (unbalanced stop).
    2. Refutation 2 (2-step trace): Tofu's `init(explicitlyRequestingAccessTo:)`
       succeeds WITHOUT calling `startAccessingSecurityScopedResource()` when an
       inherited/wrapped entry is cached (`activeKernelScope = false`).
    3. Refutation 3 (3-step trace): Un-normalized URL aliasing (`u1 ≠ u2` resolving
       to the same canonical file) causes premature kernel scope revocation while
       another live `SecurityScopedURL` handle still relies on it.
    4. Hardened `HardenedScopeState` (canonicalized key + explicit `kernelActive`
       + managed `refCount` + per-handle ownership flag): proved by **structural
       induction over ALL finite traces `List ScopedAction`** that:
         (a) `stop` is NEVER called unless `kernelActive = true`,
         (b) `refCount = 0 ↔ kernelActive = false`,
         (c) `explicitRequest` NEVER succeeds without an active kernel scope,
         (d) Canonicalized aliased URLs NEVER experience premature kernel revocation.
-/

namespace TofuVerify.SecurityScopedURL

/-! ## 1. Shared Action Vocabulary -/

inductive ScopedAction where
  /-- `SecurityScopedURL(inheritingExistingScopeOf:)` → `noteAccessingAlreadyScopedURL`. -/
  | inheritExisting
  /-- `SecurityScopedURL(accessingSystemProvidedURL:)` → `attemptToAccess(.inheritExistingScope)`. -/
  | accessSystem (startSucceeds : Bool)
  /-- `SecurityScopedURL(explicitlyRequestingAccessTo:)` → `attemptToAccess(.fail)`. -/
  | explicitRequest (startSucceeds : Bool)
  /-- `deinit` → `noteNoLongerAccessing`.
      `managesKernelScope` records whether this handle owns a managed kernel ref
      (ignored by Tofu's vulnerable code; tracked by the hardened handle). -/
  | release (managesKernelScope : Bool)
  deriving DecidableEq, Repr

/-! ## 2. Exact Model of Tofu's Vulnerable `(bookmarked, wrapped)` State Machine -/

structure TofuScopeState where
  /-- `_unsafe_urlCache[url]`: `some (bookmarked, wrapped)` or absent (`none`). -/
  entry                  : Option (Nat × Nat)
  /-- Ground-truth kernel state: `true` iff `startAccessingSecurityScopedResource`
      succeeded and has not yet been balanced by `stopAccessingSecurityScopedResource`. -/
  activeKernelScope      : Bool
  /-- Safety violation flag: `stop` executed while `activeKernelScope = false`. -/
  unbalancedStopOccurred : Bool
  /-- Safety violation flag: `explicitRequest` succeeded while `activeKernelScope = false`. -/
  explicitBypassOccurred : Bool
  deriving DecidableEq, Repr

def initTofuScopeState : TofuScopeState :=
  { entry := none
    activeKernelScope := false
    unbalancedStopOccurred := false
    explicitBypassOccurred := false }

/-- Exact transcription of `SecurityScopedURL.swift:145-208`. -/
def tofuScopeStep (s : TofuScopeState) (act : ScopedAction) : TofuScopeState :=
  match act with
  | .inheritExisting =>
      -- `noteAccessingAlreadyScopedURL` (lines 173-185)
      match s.entry with
      | some (b, w) => { s with entry := some (b, w + 1) }
      | none        => { s with entry := some (0, 1) }
  | .accessSystem startSucceeds =>
      -- `attemptToAccess(failureBehavior: .inheritExistingScope)` (lines 145-171)
      match s.entry with
      | some (b, w) =>
          if b > 0 then { s with entry := some (b + 1, w) }
          else { s with entry := some (b, w + 1) }
      | none =>
          match startSucceeds with
          | true  => { s with entry := some (1, 0), activeKernelScope := true }
          | false => { s with entry := some (0, 1) }
  | .explicitRequest startSucceeds =>
      -- `attemptToAccess(failureBehavior: .fail)` (lines 145-171)
      match s.entry with
      | some (b, w) =>
          -- BUG (line 151): returns `true` if ANY cache entry exists, even `(0, w)` with no kernel scope!
          let nextEntry := if b > 0 then some (b + 1, w) else some (b, w + 1)
          let bypassed := s.explicitBypassOccurred || !s.activeKernelScope
          { s with entry := nextEntry, explicitBypassOccurred := bypassed }
      | none =>
          match startSucceeds with
          | true  => { s with entry := some (1, 0), activeKernelScope := true }
          | false => s
  | .release _ =>
      -- `noteNoLongerAccessing` (lines 187-208): ignores handle origin!
      match s.entry with
      | none => s
      | some (b, w) =>
          let (b', w') :=
            if w > 0 then (b, w - 1)
            else if b > 0 then (b - 1, w)
            else (b, w)
          if w' = 0 ∧ b' = 0 then
            -- BUG (line 201-203): unconditionally calls `stopAccessingSecurityScopedResource()`!
            let unbal := s.unbalancedStopOccurred || !s.activeKernelScope
            { s with
              entry := none
              activeKernelScope := false
              unbalancedStopOccurred := unbal }
          else
            { s with entry := some (b', w') }

def runTofuScopeTrace : TofuScopeState → List ScopedAction → TofuScopeState
  | s, [] => s
  | s, a :: rest => runTofuScopeTrace (tofuScopeStep s a) rest

/-! ### Refutation Theorems Against Tofu's `SecurityScopedURL` -/

/-- **Refutation 1 (2-Step Unbalanced `stopAccessingSecurityScopedResource`)**:
    The 2-step trace `[.inheritExisting, .release false]` executes
    `stopAccessingSecurityScopedResource()` while `activeKernelScope = false`. -/
theorem refute_tofu_unbalanced_stop_2steps :
    ∃ trace : List ScopedAction,
      trace.length = 2 ∧
      (runTofuScopeTrace initTofuScopeState trace).unbalancedStopOccurred = true := by
  exact ⟨[.inheritExisting, .release false], rfl, by decide⟩

/-- Second 2-step witness for unbalanced stop: `accessSystem` falls back when kernel `start`
    returns `false`, then `deinit` calls `stop` anyway. -/
theorem refute_tofu_accessSystem_fallback_unbalanced_stop :
    ∃ trace : List ScopedAction,
      trace.length = 2 ∧
      (runTofuScopeTrace initTofuScopeState trace).unbalancedStopOccurred = true := by
  exact ⟨[.accessSystem false, .release false], rfl, by decide⟩

/-- **Refutation 2 (2-Step `explicitlyRequestingAccessTo` Bypass Without `start`)**:
    The 2-step trace `[.inheritExisting, .explicitRequest false]` causes
    `init(explicitlyRequestingAccessTo:)` to SUCCEED without ever calling
    `startAccessingSecurityScopedResource()`, leaving `activeKernelScope = false`! -/
theorem refute_tofu_explicit_request_bypass_2steps :
    ∃ trace : List ScopedAction,
      trace.length = 2 ∧
      (runTofuScopeTrace initTofuScopeState trace).explicitBypassOccurred = true ∧
      (runTofuScopeTrace initTofuScopeState trace).activeKernelScope = false := by
  exact ⟨[.inheritExisting, .explicitRequest false], rfl, by decide, by decide⟩

/-- Second 2-step bypass witness via `accessSystem false` followed by `explicitRequest false`. -/
theorem refute_tofu_accessSystem_then_explicit_bypass :
    ∃ trace : List ScopedAction,
      trace.length = 2 ∧
      (runTofuScopeTrace initTofuScopeState trace).explicitBypassOccurred = true ∧
      (runTofuScopeTrace initTofuScopeState trace).activeKernelScope = false := by
  exact ⟨[.accessSystem false, .explicitRequest false], rfl, by decide, by decide⟩

/-! ## 3. URL Aliasing Premature-Revoke Model (Raw Key vs Canonicalized Key) -/

inductive RawUrlAlias where
  | aliasA   -- e.g., `/var/mobile/.../Inbox/file.tofumigration`
  | aliasB   -- e.g., `/private/var/mobile/.../Inbox/file.tofumigration`
  deriving DecidableEq, Repr

/-- Both raw URLs resolve to the exact same canonical filesystem resource (`0`). -/
def canonicalizeAlias : RawUrlAlias → Nat
  | .aliasA => 0
  | .aliasB => 0

inductive AliasedAction where
  | acquire (u : RawUrlAlias) (startSucceeds : Bool)
  | release (u : RawUrlAlias)
  deriving DecidableEq, Repr

structure TofuAliasedState where
  countA          : Nat   -- `_unsafe_urlCache[aliasA]`
  countB          : Nat   -- `_unsafe_urlCache[aliasB]`
  kernelActive    : Bool  -- single underlying kernel file resource
  prematureRevoke : Bool  -- `kernelActive` became `false` while live handles remain!
  deriving DecidableEq, Repr

def initTofuAliasedState : TofuAliasedState :=
  { countA := 0, countB := 0, kernelActive := false, prematureRevoke := false }

def tofuAliasedStep (s : TofuAliasedState) (act : AliasedAction) : TofuAliasedState :=
  match act with
  | .acquire .aliasA ok =>
      if s.countA > 0 then { s with countA := s.countA + 1 }
      else match ok with
           | true  => { s with countA := 1, kernelActive := true }
           | false => s
  | .acquire .aliasB ok =>
      if s.countB > 0 then { s with countB := s.countB + 1 }
      else match ok with
           | true  => { s with countB := 1, kernelActive := true }
           | false => s
  | .release .aliasA =>
      match s.countA with
      | 0 => s
      | 1 =>
          -- Raw key `aliasA` hits 0 → calls `stop` on the underlying resource while `countB > 0`!
          let prem := s.prematureRevoke || (s.countB > 0)
          { s with countA := 0, kernelActive := false, prematureRevoke := prem }
      | n + 2 => { s with countA := n + 1 }
  | .release .aliasB =>
      match s.countB with
      | 0 => s
      | 1 =>
          let prem := s.prematureRevoke || (s.countA > 0)
          { s with countB := 0, kernelActive := false, prematureRevoke := prem }
      | n + 2 => { s with countB := n + 1 }

def runTofuAliasedTrace : TofuAliasedState → List AliasedAction → TofuAliasedState
  | s, [] => s
  | s, a :: rest => runTofuAliasedTrace (tofuAliasedStep s a) rest

/-- **Refutation 3 (3-Step URL Aliasing Premature Kernel Revocation)**:
    Because `_unsafe_urlCache` is keyed by un-normalized `URL` (`SecurityScopedURL.swift:137`),
    acquiring `aliasA`, acquiring `aliasB`, then releasing `aliasA` revokes kernel access
    while `aliasB` still holds a live reference! -/
theorem refute_tofu_alias_premature_revoke_3steps :
    ∃ trace : List AliasedAction,
      trace.length = 3 ∧
      (runTofuAliasedTrace initTofuAliasedState trace).prematureRevoke = true ∧
      (runTofuAliasedTrace initTofuAliasedState trace).kernelActive = false ∧
      (runTofuAliasedTrace initTofuAliasedState trace).countB = 1 := by
  exact ⟨[.acquire .aliasA true, .acquire .aliasB true, .release .aliasA],
         rfl, by decide, by decide, by decide⟩

/-! ## 4. Hardened Canonicalized `HardenedScopeState` & All-Traces Induction Proofs -/

structure HardenedScopeState where
  /-- Canonicalized URL identity (`url.normalized()`). -/
  canonicalKey          : Nat
  /-- Explicit kernel scope state: `true` iff `startAccessingSecurityScopedResource` is active. -/
  kernelActive          : Bool
  /-- Exact count of live handles backed by the active kernel scope (`managesKernelScope = true`). -/
  refCount              : Nat
  /-- Count of externally-scoped inherited handles (`managesKernelScope = false`, never calls `stop`). -/
  inheritedCount        : Nat
  /-- Violation monitor: `true` if `stop` were ever called while `kernelActive = false`. -/
  unbalancedStop        : Bool
  /-- Violation monitor: `true` if `explicitRequest` ever succeeded while `kernelActive = false`. -/
  explicitWithoutKernel : Bool
  deriving DecidableEq, Repr

def initHardenedScopeState (canonKey : Nat) : HardenedScopeState :=
  { canonicalKey := canonKey
    kernelActive := false
    refCount := 0
    inheritedCount := 0
    unbalancedStop := false
    explicitWithoutKernel := false }

/-- Hardened transition function enforcing strict linear kernel-scope discipline.
    Returns `(nextState, succeeded)`. -/
def hardenedScopeStepWithResult (s : HardenedScopeState) (act : ScopedAction) :
    HardenedScopeState × Bool :=
  match act with
  | .inheritExisting =>
      ({ s with inheritedCount := s.inheritedCount + 1 }, true)
  | .accessSystem startSucceeds =>
      match s.kernelActive with
      | true =>
          ({ s with refCount := s.refCount + 1 }, true)
      | false =>
          match startSucceeds with
          | true =>
              ({ s with kernelActive := true, refCount := s.refCount + 1 }, true)
          | false =>
              ({ s with inheritedCount := s.inheritedCount + 1 }, true)
  | .explicitRequest startSucceeds =>
      match s.kernelActive with
      | true =>
          -- Active kernel scope already held: increment managed refCount.
          ({ s with refCount := s.refCount + 1 }, true)
      | false =>
          -- Must acquire kernel scope via `startAccessingSecurityScopedResource()`.
          match startSucceeds with
          | true =>
              ({ s with kernelActive := true, refCount := s.refCount + 1 }, true)
          | false =>
              -- Access denied: never bypasses kernel check even if `inheritedCount > 0`!
              (s, false)
  | .release managesKernelScope =>
      match managesKernelScope with
      | false =>
          -- Inherited handle deinit: NEVER invokes `stopAccessingSecurityScopedResource()`.
          ({ s with inheritedCount := s.inheritedCount - 1 }, true)
      | true =>
          match s.refCount with
          | 0 =>
              -- No active managed handle: safe no-op, never calls `stop`.
              (s, false)
          | 1 =>
              -- Last managed handle released: invoke `stop` ONLY if `kernelActive = true`.
              match s.kernelActive with
              | true =>
                  ({ s with refCount := 0, kernelActive := false }, true)
              | false =>
                  -- Monitor records violation (proved unreachable below!).
                  ({ s with refCount := 0, unbalancedStop := true }, false)
          | n + 2 =>
              ({ s with refCount := n + 1 }, true)

def hardenedScopeStep (s : HardenedScopeState) (act : ScopedAction) : HardenedScopeState :=
  (hardenedScopeStepWithResult s act).1

def runHardenedScopeTrace : HardenedScopeState → List ScopedAction → HardenedScopeState
  | s, [] => s
  | s, a :: rest => runHardenedScopeTrace (hardenedScopeStep s a) rest

/-- Master Linear-Resource Safety Invariant for `HardenedScopeState`. -/
def HardenedScopeInv (s : HardenedScopeState) : Prop :=
  (s.refCount = 0 ↔ s.kernelActive = false) ∧
  s.unbalancedStop = false ∧
  s.explicitWithoutKernel = false

theorem initHardenedScopeState_inv (canonKey : Nat) :
    HardenedScopeInv (initHardenedScopeState canonKey) := by
  dsimp [HardenedScopeInv, initHardenedScopeState]
  exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, rfl, rfl⟩

/-- Single-step preservation of `HardenedScopeInv` across ALL actions. -/
theorem hardenedScopeStep_preserves_inv (s : HardenedScopeState) (act : ScopedAction)
    (hinv : HardenedScopeInv s) :
    HardenedScopeInv (hardenedScopeStep s act) := by
  dsimp [HardenedScopeInv] at hinv ⊢
  have ⟨hbal, hunbal, hexpl⟩ := hinv
  cases act with
  | inheritExisting =>
    dsimp [hardenedScopeStep, hardenedScopeStepWithResult]
    exact ⟨hbal, hunbal, hexpl⟩
  | accessSystem startOk =>
    dsimp [hardenedScopeStep, hardenedScopeStepWithResult]
    cases hk : s.kernelActive with
    | true =>
      dsimp
      exact ⟨⟨fun h => by omega, fun h => by cases h⟩, hunbal, hexpl⟩
    | false =>
      dsimp
      cases startOk with
      | true =>
        dsimp
        exact ⟨⟨fun h => by omega, fun h => by cases h⟩, hunbal, hexpl⟩
      | false =>
        dsimp
        simp only [hk] at hbal ⊢
        exact ⟨hbal, hunbal, hexpl⟩
  | explicitRequest startOk =>
    dsimp [hardenedScopeStep, hardenedScopeStepWithResult]
    cases hk : s.kernelActive with
    | true =>
      dsimp
      exact ⟨⟨fun h => by omega, fun h => by cases h⟩, hunbal, hexpl⟩
    | false =>
      dsimp
      cases startOk with
      | true =>
        dsimp
        exact ⟨⟨fun h => by omega, fun h => by cases h⟩, hunbal, hexpl⟩
      | false =>
        dsimp
        simp only [hk] at hbal ⊢
        exact ⟨hbal, hunbal, hexpl⟩
  | release manages =>
    dsimp [hardenedScopeStep, hardenedScopeStepWithResult]
    cases manages with
    | false =>
      dsimp
      exact ⟨hbal, hunbal, hexpl⟩
    | true =>
      dsimp
      cases hr : s.refCount with
      | zero =>
        dsimp
        simp only [hr] at hbal ⊢
        exact ⟨hbal, hunbal, hexpl⟩
      | succ m =>
        cases m with
        | zero =>
          dsimp
          cases hk : s.kernelActive with
          | true =>
            dsimp
            exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, hunbal, hexpl⟩
          | false =>
            have hzero : s.refCount = 0 := hbal.mpr hk
            rw [hr] at hzero
            cases hzero
        | succ k =>
          dsimp
          cases hk : s.kernelActive with
          | true =>
            exact ⟨⟨fun h => by omega, fun h => by cases h⟩, hunbal, hexpl⟩
          | false =>
            have hzero : s.refCount = 0 := hbal.mpr hk
            rw [hr] at hzero
            cases hzero

/-- Inductive preservation over arbitrary finite traces `trace : List ScopedAction`. -/
theorem hardenedScopeTrace_preserves_inv (trace : List ScopedAction) :
    ∀ s : HardenedScopeState,
      HardenedScopeInv s →
      HardenedScopeInv (runHardenedScopeTrace s trace) := by
  induction trace with
  | nil =>
    intro s hinv
    exact hinv
  | cons act rest ih =>
    intro s hinv
    dsimp [runHardenedScopeTrace]
    exact ih (hardenedScopeStep s act) (hardenedScopeStep_preserves_inv s act hinv)

/-- **Master Trace Theorem (All Finite Traces `List ScopedAction`)**:
    Starting from `initHardenedScopeState canonKey`, EVERY finite trace preserves:
      (a) `unbalancedStop = false` (`stop` is NEVER called unless `kernelActive = true`),
      (b) `refCount = 0 ↔ kernelActive = false` (exact linear resource balance),
      (c) `explicitWithoutKernel = false`. -/
theorem hardened_scope_all_traces_safe (canonKey : Nat) (trace : List ScopedAction) :
    HardenedScopeInv (runHardenedScopeTrace (initHardenedScopeState canonKey) trace) :=
  hardenedScopeTrace_preserves_inv trace (initHardenedScopeState canonKey)
    (initHardenedScopeState_inv canonKey)

/-- **Corollary (a)**: `stop` is NEVER called while `kernelActive = false` on any finite trace. -/
theorem hardened_never_unbalanced_stop (canonKey : Nat) (trace : List ScopedAction) :
    (runHardenedScopeTrace (initHardenedScopeState canonKey) trace).unbalancedStop = false :=
  (hardened_scope_all_traces_safe canonKey trace).2.1

/-- **Corollary (b)**: `refCount = 0 ↔ kernelActive = false` holds after every finite trace. -/
theorem hardened_refcount_iff_kernel_inactive (canonKey : Nat) (trace : List ScopedAction) :
    (runHardenedScopeTrace (initHardenedScopeState canonKey) trace).refCount = 0 ↔
    (runHardenedScopeTrace (initHardenedScopeState canonKey) trace).kernelActive = false :=
  (hardened_scope_all_traces_safe canonKey trace).1

/-- **Corollary (c)**: `explicitRequest` NEVER succeeds without leaving an active kernel scope
    (`kernelActive = true`) after ANY finite prefix trace! -/
theorem hardened_explicit_request_requires_active_kernel (canonKey : Nat)
    (prefixTrace : List ScopedAction) (startSucceeds : Bool) :
    let s := runHardenedScopeTrace (initHardenedScopeState canonKey) prefixTrace
    let res := hardenedScopeStepWithResult s (.explicitRequest startSucceeds)
    res.2 = true → res.1.kernelActive = true ∧ 0 < res.1.refCount := by
  dsimp [hardenedScopeStepWithResult]
  cases hk : (runHardenedScopeTrace (initHardenedScopeState canonKey) prefixTrace).kernelActive with
  | true =>
    dsimp
    intro _
    exact ⟨rfl, by omega⟩
  | false =>
    dsimp
    cases startSucceeds with
    | true =>
      dsimp
      intro _
      exact ⟨rfl, by omega⟩
    | false =>
      dsimp
      intro hok
      cases hok

/-! ## 5. Canonicalized Aliased Trace Theorem (Zero Premature Revocation) -/

/-- Canonicalized translation of aliased URL actions onto the shared canonical key `0`. -/
def aliasedToCanonicalAction : AliasedAction → ScopedAction
  | .acquire _ ok => .explicitRequest ok
  | .release _    => .release true

def runHardenedAliasedTrace (trace : List AliasedAction) : HardenedScopeState :=
  runHardenedScopeTrace (initHardenedScopeState (canonicalizeAlias .aliasA))
    (trace.map aliasedToCanonicalAction)

/-- **Canonical Alias Coherence Theorem**:
    Because all aliases (`aliasA`, `aliasB`) map through `canonicalizeAlias` to the same
    canonical key (`0`), for EVERY finite trace of aliased acquisitions and releases,
    whenever ANY alias still holds a managed reference (`refCount > 0`), `kernelActive = true`
    (premature revocation is impossible!). -/
theorem hardened_aliased_trace_no_premature_revoke (trace : List AliasedAction) :
    let s := runHardenedAliasedTrace trace
    (0 < s.refCount → s.kernelActive = true) ∧ s.unbalancedStop = false := by
  have hinv := hardened_scope_all_traces_safe (canonicalizeAlias .aliasA)
    (trace.map aliasedToCanonicalAction)
  dsimp [runHardenedAliasedTrace]
  refine ⟨?_, hinv.2.1⟩
  intro hpos
  cases hk : (runHardenedScopeTrace (initHardenedScopeState (canonicalizeAlias .aliasA))
               (trace.map aliasedToCanonicalAction)).kernelActive with
  | true => rfl
  | false =>
    have hz := hinv.1.mpr hk
    omega

/-- Concrete check on the 3-step alias witness: releasing `aliasA` leaves `refCount = 1`
    and `kernelActive = true` for `aliasB`! -/
theorem hardened_alias_3step_stays_active :
    let s := runHardenedAliasedTrace [.acquire .aliasA true, .acquire .aliasB true, .release .aliasA]
    s.refCount = 1 ∧ s.kernelActive = true ∧ s.unbalancedStop = false := by
  dsimp
  decide

end TofuVerify.SecurityScopedURL
