-- SPDX-License-Identifier: ISC
/-
  TofuVerify/OtpArithmetic.lean

  Formal verification of Tofu's OTP arithmetic, integer-width conversions,
  `alignmentSafeLoad` slice bounds, and RFC 4226 / RFC 6238 dynamic truncation.

  Models:
    * `Tofu/Models/Account.swift` (`init?(url:)`, `init?(coder:)`, `encode(with:)`)
    * `Tofu/Models/Password.swift` (`valueForDate(_:)`, `digits`, `period`)
    * `Tofu/Models/Algorithm.swift` (`digestLength`)
    * `Tofu/Extensions/Data.swift` (`alignmentSafeLoad(fromByteOffset:as:)`)

  Every theorem is proved purely in Lean 4 core `Init` (zero external dependencies,
  zero unproven obligations, custom postulates, or escape hatches).
-/

namespace TofuVerify.OtpArithmetic

/-! ## 1. Swift Integer Bounds & Checked Conversion Semantics -/

def INT32_MIN  : Int := -2147483648
def INT32_MAX  : Int := 2147483647
def UINT32_MAX : Nat := 4294967295
def INT64_MIN  : Int := -9223372036854775808
def INT64_MAX  : Int := 9223372036854775807
def UINT64_MAX : Nat := 18446744073709551615

abbrev isInt32 (x : Int) : Prop := INT32_MIN ≤ x ∧ x ≤ INT32_MAX
abbrev isInt64 (x : Int) : Prop := INT64_MIN ≤ x ∧ x ≤ INT64_MAX
abbrev isUInt32Int (x : Int) : Prop := 0 ≤ x ∧ x ≤ (UINT32_MAX : Int)
abbrev isUInt64Int (x : Int) : Prop := 0 ≤ x ∧ x ≤ (UINT64_MAX : Int)

/-- Swift `Int32(x)` traps (`none`) when `x ∉ [-2^31, 2^31 - 1]`. -/
def swiftToInt32 (x : Int) : Option Int :=
  if INT32_MIN ≤ x ∧ x ≤ INT32_MAX then some x else none

/-- Swift `UInt64(x)` traps (`none`) when `x ∉ [0, 2^64 - 1]`. -/
def swiftToUInt64 (x : Int) : Option Nat :=
  if 0 ≤ x ∧ x ≤ (UINT64_MAX : Int) then some x.toNat else none

/-! ## 2. Helper Lemmas & Binary-Tree Bounded Checker for Exact Bitwise Equivalences -/

theorem ite_of_true.{u} {c : Prop} [Decidable c] {α : Sort u} {t e : α} (hc : c) :
    (if c then t else e) = t := by
  split
  · rfl
  · contradiction

theorem ite_of_false.{u} {c : Prop} [Decidable c] {α : Sort u} {t e : α} (hnc : ¬ c) :
    (if c then t else e) = e := by
  split
  · contradiction
  · rfl

/-- Divide-and-conquer bounded checker over `[base, base + 2^k)` (recursion depth `k`, never hits `maxRecDepth`). -/
def allPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, base, p => p base
  | k + 1, base, p => allPow2 k base p && allPow2 k (base + 2 ^ k) p

theorem allPow2_sound (k : Nat) :
    ∀ (base : Nat) (p : Nat → Bool),
      allPow2 k base p = true →
      ∀ x, base ≤ x → x < base + 2 ^ k → p x = true := by
  induction k with
  | zero =>
    intro base p h x hlo hhi
    have hpow : 2 ^ 0 = 1 := rfl
    have hx : x = base := by omega
    rw [hx]
    exact h
  | succ m ih =>
    intro base p h x hlo hhi
    dsimp [allPow2] at h
    cases h1 : allPow2 m base p
    · rw [h1] at h; cases h
    · rw [h1] at h
      cases h2 : allPow2 m (base + 2 ^ m) p
      · rw [h2] at h; cases h
      · have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
          rw [Nat.pow_succ]; omega
        cases Nat.lt_or_ge x (base + 2 ^ m) with
        | inl hlt => exact ih base p h1 x hlo hlt
        | inr hge => exact ih (base + 2 ^ m) p h2 x hge (by omega)

theorem bitmask_7f_eq_mod128 : ∀ b : Nat, b < 256 → (b &&& 0x7f) = b % 128 := by
  have hall : allPow2 8 0 (fun b => decide ((b &&& 0x7f) = b % 128)) = true := by decide
  intro b hb
  have h := allPow2_sound 8 0 (fun b => decide ((b &&& 0x7f) = b % 128)) hall b (Nat.zero_le b) hb
  exact of_decide_eq_true h

theorem bitmask_0f_eq_mod16 : ∀ b : Nat, b < 256 → (b &&& 0x0f) = b % 16 := by
  have hall : allPow2 8 0 (fun b => decide ((b &&& 0x0f) = b % 16)) = true := by decide
  intro b hb
  have h := allPow2_sound 8 0 (fun b => decide ((b &&& 0x0f) = b % 16)) hall b (Nat.zero_le b) hb
  exact of_decide_eq_true h

/-! ## 3. HMAC Algorithm & RFC 4226 Dynamic Truncation -/

inductive Algorithm where
  | sha1
  | sha256
  | sha512
  deriving DecidableEq, Repr

def Algorithm.rawValue : Algorithm → Int
  | .sha1   => 0
  | .sha256 => 1
  | .sha512 => 2

def Algorithm.digestLength : Algorithm → Nat
  | .sha1   => 20
  | .sha256 => 32
  | .sha512 => 64

def byteAt : List Nat → Nat → Nat
  | [], _ => 0
  | b :: _, 0 => b
  | _ :: bs, i + 1 => byteAt bs i

def lastByte : List Nat → Nat
  | [] => 0
  | [b] => b
  | _ :: b :: bs => lastByte (b :: bs)

theorem byteAt_lt_256 (bs : List Nat) (hbytes : ∀ b, b ∈ bs → b < 256) (i : Nat) :
    byteAt bs i < 256 := by
  induction bs generalizing i with
  | nil => dsimp [byteAt]; omega
  | cons b bs ih =>
    cases i with
    | zero =>
      dsimp [byteAt]
      exact hbytes b (by simp)
    | succ j =>
      dsimp [byteAt]
      exact ih (fun x hx => hbytes x (by simp [hx])) j

theorem lastByte_lt_256 (bs : List Nat) (hbytes : ∀ b, b ∈ bs → b < 256) :
    lastByte bs < 256 := by
  induction bs with
  | nil => dsimp [lastByte]; omega
  | cons b bs ih =>
    cases bs with
    | nil =>
      dsimp [lastByte]
      exact hbytes b (by simp)
    | cons b2 bs2 =>
      dsimp [lastByte]
      exact ih (fun x hx => hbytes x (by simp [hx]))

/-- RFC 4226 Section 5.3 dynamic truncation offset (`digest[digestLength - 1] & 0x0f`). -/
def rfc4226Offset (digest : List Nat) : Nat :=
  lastByte digest &&& 0x0f

/-- RFC 4226 Section 5.3 31-bit big-endian masked integer (`& 0x7fffffff`). -/
def rfc4226Trunc31 (b0 b1 b2 b3 : Nat) : Nat :=
  (b0 &&& 0x7f) * 16777216 + b1 * 65536 + b2 * 256 + b3

def rfc4226DynamicTruncate (digest : List Nat) : Nat :=
  let off := rfc4226Offset digest
  rfc4226Trunc31
    (byteAt digest off)
    (byteAt digest (off + 1))
    (byteAt digest (off + 2))
    (byteAt digest (off + 3))

theorem safe_digest_offset_in_bounds (alg : Algorithm) (last : Nat) (hl : last < 256) :
    (last &&& 0x0f) + 4 ≤ alg.digestLength := by
  rw [bitmask_0f_eq_mod16 last hl]
  cases alg <;> dsimp [Algorithm.digestLength] <;> omega

theorem rfc4226_trunc31_lt_2pow31 (b0 b1 b2 b3 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    rfc4226Trunc31 b0 b1 b2 b3 < 2147483648 := by
  dsimp [rfc4226Trunc31]
  rw [bitmask_7f_eq_mod128 b0 h0]
  omega

theorem rfc4226_trunc31_eq_be32_mod (b0 b1 b2 b3 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    rfc4226Trunc31 b0 b1 b2 b3 =
      (b0 * 16777216 + b1 * 65536 + b2 * 256 + b3) % 2147483648 := by
  dsimp [rfc4226Trunc31]
  rw [bitmask_7f_eq_mod128 b0 h0]
  omega

theorem rfc4226_dynamicTruncate_lt_2pow31 (digest : List Nat)
    (hbytes : ∀ b, b ∈ digest → b < 256) :
    rfc4226DynamicTruncate digest < 2147483648 := by
  dsimp [rfc4226DynamicTruncate]
  exact rfc4226_trunc31_lt_2pow31 _ _ _ _
    (byteAt_lt_256 digest hbytes _)
    (byteAt_lt_256 digest hbytes _)
    (byteAt_lt_256 digest hbytes _)
    (byteAt_lt_256 digest hbytes _)

/-- Exact integer powers of 10 replacing `UInt32(pow(10, Float(digits)))`. -/
def pow10Table (d : Nat) : Nat :=
  match d with
  | 6 => 1000000
  | 7 => 10000000
  | 8 => 100000000
  | 9 => 1000000000
  | _ => 10 ^ d

theorem pow10_pos (d : Nat) : 0 < 10 ^ d := by
  induction d with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem pow10Table_valid_spec (d : Nat) (hlo : 6 ≤ d) (hhi : d ≤ 9) :
    pow10Table d = 10 ^ d ∧ 0 < pow10Table d ∧ pow10Table d ≤ UINT32_MAX := by
  have hcases : d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  cases hcases with
  | inl h => subst h; decide
  | inr h =>
    cases h with
    | inl h => subst h; decide
    | inr h =>
      cases h with
      | inl h => subst h; decide
      | inr h => subst h; decide

/-- RFC 4226 Appendix D counter = 0 HMAC-SHA1 test vector (`"755224"`, cf. `PasswordTests.swift:8`). -/
def rfc4226Counter0Digest : List Nat :=
  [0xcc, 0x93, 0xcf, 0x18, 0x50, 0x8d, 0x94, 0x93, 0x4c, 0x64,
   0xb6, 0x5d, 0x8b, 0xa7, 0x66, 0x7f, 0xb7, 0xcd, 0xe4, 0xb0]

theorem rfc4226_test_vector_counter0 :
    rfc4226DynamicTruncate rfc4226Counter0Digest = 1284755224 ∧
    rfc4226DynamicTruncate rfc4226Counter0Digest % pow10Table 6 = 755224 := by
  decide

/-! ## 4. Exact Model of Tofu's Vulnerable `Account` & `Password` Arithmetic -/

structure TofuAccountModel where
  algorithm : Algorithm
  secret    : List Nat
  digits    : Int       -- parsed as 64-bit Swift `Int`
  period    : Int       -- parsed as 64-bit Swift `Int`
  counter   : Int       -- parsed as 64-bit Swift `Int`
  timeBased : Bool
  deriving DecidableEq, Repr

/-- Acceptance predicate of `Account.init?(url:)` (`Account.swift:16-58`):
    accepts any `Int64` `counter` (including `< 0` and `> Int32.max`) and any `Int64` `period ≥ 1`. -/
abbrev tofuUrlParseAccepted (a : TofuAccountModel) : Prop :=
  isInt64 a.digits ∧ 6 ≤ a.digits ∧ a.digits ≤ 9 ∧
  isInt64 a.period ∧ 1 ≤ a.period ∧
  isInt64 a.counter ∧
  0 < a.secret.length

/-- Acceptance predicate of `Account.init?(coder:)` (`Account.swift:60-73`):
    decodes `Int32` fields with ZERO validation on `secret.length`, `digits`, `period`, or `counter`. -/
abbrev tofuCoderDecodeAccepted (a : TofuAccountModel) : Prop :=
  isInt32 a.digits ∧ isInt32 a.period ∧ isInt32 a.counter

structure EncodedInt32Account where
  algorithm : Int
  digits    : Int
  counter   : Int
  period    : Int
  timeBased : Bool
  secret    : List Nat
  deriving DecidableEq, Repr

/-- Exact model of `Account.encode(with:)` (`Account.swift:75-84`):
    converts `digits`, `counter`, `period` via trapping `Int32(...)`. -/
def tofuAccountEncode (a : TofuAccountModel) : Option EncodedInt32Account :=
  match swiftToInt32 a.digits, swiftToInt32 a.counter, swiftToInt32 a.period with
  | some d, some c, some p =>
      some { algorithm := a.algorithm.rawValue
             digits := d
             counter := c
             period := p
             timeBased := a.timeBased
             secret := a.secret }
  | _, _, _ => none

/-- Exact model of counter computation in `Password.valueForDate(_:)` (`Password.swift:56`):
    `timeBased ? UInt64(date.timeIntervalSince1970) / UInt64(period) : UInt64(self.counter)`.
    Returns `none` iff Swift traps at runtime. -/
def tofuEffectiveCounter (a : TofuAccountModel) (epochSec : Int) : Option Nat :=
  if a.timeBased then
    match swiftToUInt64 epochSec, swiftToUInt64 a.period with
    | some ts, some p =>
        if p = 0 then none else some (ts / p)
    | _, _ => none
  else
    swiftToUInt64 a.counter

/-- Exact model of `Password.valueForDate(_:)` (`Password.swift:55-66`). -/
def tofuValueForDate (a : TofuAccountModel) (epochSec : Int)
    (hmac : Algorithm → List Nat → Nat → List Nat) : Option Nat :=
  match tofuEffectiveCounter a epochSec with
  | none => none
  | some c =>
    let d := hmac a.algorithm a.secret c
    if a.digits < 6 ∨ a.digits > 9 then none
    else some (rfc4226DynamicTruncate d % pow10Table a.digits.toNat)

/-- Constant dummy HMAC returning a valid 20-byte RFC 4226 digest (used in trap refutations). -/
def dummyHmac (_ : Algorithm) (_ : List Nat) (_ : Nat) : List Nat :=
  rfc4226Counter0Digest

/-! ## 5. Refutation Theorems Against Tofu's Arithmetic -/

/-- **Refutation 1 (Permanent Launch-Brick DoS via Negative HOTP Counter)**:
    Tofu's `Account.init?(url:)` accepts `counter = -1`, `Account.encode` succeeds
    (persisting `Int32(-1)` into Keychain!), yet `Password.valueForDate` traps (`none`)
    on `UInt64(-1)` every time the account cell renders on launch. -/
theorem refute_hotp_negative_counter_traps_valueForDate :
    ∃ a : TofuAccountModel,
      tofuUrlParseAccepted a ∧
      (∃ enc, tofuAccountEncode a = some enc) ∧
      tofuValueForDate a 1700000000 dummyHmac = none := by
  refine ⟨{ algorithm := .sha1
            secret := [0x48, 0x65, 0x6c, 0x6c, 0x6f]
            digits := 6
            period := 30
            counter := -1
            timeBased := false },
          by decide,
          ⟨{ algorithm := 0
             digits := 6
             counter := -1
             period := 30
             timeBased := false
             secret := [0x48, 0x65, 0x6c, 0x6c, 0x6f] },
           by decide⟩,
          by decide⟩

/-- **Refutation 2 (RFC 4226 Valid 64-Bit Counter Traps `Account.encode`)**:
    RFC 4226 counters are 64-bit unsigned integers (`[0, 2^64 - 1]`).
    `counter = 2^31 = 2147483648` is accepted by `Account.init?(url:)` and valid per RFC 4226,
    yet traps (`none`) in `Account.encode(with:)` due to `Int32(password.counter)`. -/
theorem refute_hotp_rfc4226_counter_traps_encode :
    ∃ a : TofuAccountModel,
      tofuUrlParseAccepted a ∧
      isUInt64Int a.counter ∧
      tofuAccountEncode a = none := by
  refine ⟨{ algorithm := .sha1
            secret := [0x48, 0x65, 0x6c, 0x6c, 0x6f]
            digits := 6
            period := 30
            counter := 2147483648
            timeBased := false },
          by decide, by decide, by decide⟩

/-- **Refutation 3 (Large TOTP `period` Accepted by URL Parser, Traps `Account.encode`)**:
    `period = 2^31 = 2147483648` satisfies `period ≥ 1` in `Account.init?(url:)`,
    yet traps (`none`) in `Account.encode(with:)` due to `Int32(password.period)`. -/
theorem refute_totp_large_period_traps_encode :
    ∃ a : TofuAccountModel,
      tofuUrlParseAccepted a ∧
      a.timeBased = true ∧
      tofuAccountEncode a = none := by
  refine ⟨{ algorithm := .sha1
            secret := [0x48, 0x65, 0x6c, 0x6c, 0x6f]
            digits := 6
            period := 2147483648
            counter := 0
            timeBased := true },
          by decide, rfl, by decide⟩

/-- **Refutation 4 (Pre-1970 System Clock Traps TOTP `Password.valueForDate`)**:
    For a completely valid TOTP account, any negative Unix epoch timestamp (e.g., `-1`)
    traps (`none`) in `UInt64(date.timeIntervalSince1970)`. -/
theorem refute_totp_negative_epoch_traps_valueForDate :
    ∃ (a : TofuAccountModel) (epochSec : Int),
      tofuUrlParseAccepted a ∧
      a.timeBased = true ∧
      epochSec < 0 ∧
      tofuValueForDate a epochSec dummyHmac = none := by
  refine ⟨{ algorithm := .sha1
            secret := [0x48, 0x65, 0x6c, 0x6c, 0x6f]
            digits := 6
            period := 30
            counter := 0
            timeBased := true },
          -1, by decide, rfl, by omega, by decide⟩

/-- **Refutation 5 (`Data.alignmentSafeLoad` Negative Offset & Int64 Overflow Bypass)**:
    `Data.swift:112` checks only `count >= (offset + size)` without `offset >= 0`
    or overflow-safe subtraction `offset <= count - size`. -/
def tofuAlignmentSafeLoadGuard (bufLen offset loadSize : Int) : Bool :=
  decide (bufLen ≥ offset + loadSize)

abbrev validSliceBounds (bufLen offset loadSize : Int) : Prop :=
  0 ≤ offset ∧ 0 ≤ loadSize ∧ offset + loadSize ≤ bufLen ∧ isInt64 (offset + loadSize)

theorem refute_alignmentSafeLoad_negative_offset_traps :
    ∃ bufLen offset : Int,
      0 ≤ bufLen ∧ isInt64 bufLen ∧ isInt64 offset ∧
      tofuAlignmentSafeLoadGuard bufLen offset 4 = true ∧
      ¬ validSliceBounds bufLen offset 4 := by
  refine ⟨20, -1, by omega, by decide, by decide, by decide, by decide⟩

theorem refute_alignmentSafeLoad_int64_overflow_traps :
    ∃ offset : Int,
      isInt64 offset ∧ 0 ≤ offset ∧ ¬ isInt64 (offset + 4) := by
  refine ⟨9223372036854775805, by decide, by omega, by decide⟩

/-- **Refutation 6 (`Account.init?(coder:)` Unvalidated Empty Secret & Zero Period)**:
    Keychain/archive deserialization does not re-validate `secret.count > 0`,
    `digits ∈ [6, 9]`, `period ≥ 1`, or `counter ≥ 0`. -/
theorem refute_coder_accepts_empty_secret_and_zero_period :
    ∃ a : TofuAccountModel,
      tofuCoderDecodeAccepted a ∧ a.secret.length = 0 ∧ a.period = 0 ∧ a.counter = -1 := by
  refine ⟨{ algorithm := .sha1
            secret := []
            digits := 0
            period := 0
            counter := -1
            timeBased := false },
          by decide, rfl, rfl, rfl⟩

/-! ## 6. Hardened `SafePassword` / `SafeAccount` Types & Totality Proofs -/

/-- Hardened password configuration enforcing RFC 4226 / RFC 6238 invariants by type. -/
structure SafePassword where
  algorithm       : Algorithm
  secret          : List Nat
  hSecretNonEmpty : 0 < secret.length
  hSecretBytes    : ∀ b, b ∈ secret → b < 256
  digits          : Nat
  hDigitsLo       : 6 ≤ digits
  hDigitsHi       : digits ≤ 9
  period          : Nat
  hPeriodLo       : 1 ≤ period
  hPeriodHi       : period ≤ UINT32_MAX
  counter         : UInt64
  timeBased       : Bool

structure SafeAccount where
  name     : Option String
  issuer   : Option String
  password : SafePassword

structure EncodedSafeAccount where
  algorithm : Int
  digits    : Nat
  period    : Nat
  counter   : UInt64
  timeBased : Bool
  secret    : List Nat
  deriving DecidableEq, Repr

/-- Hardened 64-bit encoding: never truncates `counter` or `period` to `Int32`. -/
def safeAccountEncode (a : SafeAccount) : Option EncodedSafeAccount :=
  if 6 ≤ a.password.digits ∧ a.password.digits ≤ 9 ∧
     1 ≤ a.password.period ∧ a.password.period ≤ UINT32_MAX ∧
     0 < a.password.secret.length then
    some { algorithm := a.password.algorithm.rawValue
           digits := a.password.digits
           period := a.password.period
           counter := a.password.counter
           timeBased := a.password.timeBased
           secret := a.password.secret }
  else
    none

/-- **Totality Theorem 1 (`safeAccountEncode` Never Traps)**:
    Every `SafeAccount` encodes cleanly with zero `Int32` overflow/truncation. -/
theorem safe_encode_total (a : SafeAccount) :
    ∃ enc, safeAccountEncode a = some enc := by
  dsimp [safeAccountEncode]
  have hcond :
      6 ≤ a.password.digits ∧ a.password.digits ≤ 9 ∧
      1 ≤ a.password.period ∧ a.password.period ≤ UINT32_MAX ∧
      0 < a.password.secret.length :=
    ⟨a.password.hDigitsLo, a.password.hDigitsHi,
     a.password.hPeriodLo, a.password.hPeriodHi,
     a.password.hSecretNonEmpty⟩
  rw [ite_of_true hcond]
  exact ⟨_, rfl⟩

/-- Hardened counter derivation: total for all `0 ≤ timestampSec ≤ UINT64_MAX`. -/
def safeEffectiveCounter (p : SafePassword) (timestampSec : Int) : Option Nat :=
  match p.timeBased with
  | true =>
    match swiftToUInt64 timestampSec with
    | some ts => some (ts / p.period)
    | none => none
  | false =>
    some p.counter.toNat

/-- Hardened RFC 4226 / RFC 6238 OTP generation using exact integer `pow10Table`. -/
def safeValueForDate (p : SafePassword) (timestampSec : Int)
    (hmac : Algorithm → List Nat → Nat → List Nat) : Option Nat :=
  match safeEffectiveCounter p timestampSec with
  | none => none
  | some c =>
    let digest := hmac p.algorithm p.secret c
    if digest.length = p.algorithm.digestLength then
      some (rfc4226DynamicTruncate digest % pow10Table p.digits)
    else
      none

/-- **Totality Theorem 2 (`safeValueForDate` Never Traps)**:
    For every `SafePassword`, every non-negative Unix timestamp fitting in `UInt64`,
    and every HMAC implementation producing a digest of `p.algorithm.digestLength` bytes,
    `safeValueForDate` always succeeds with `some otp`. -/
theorem safe_valueForDate_total (p : SafePassword) (timestampSec : Int)
    (hTs : isUInt64Int timestampSec)
    (hmac : Algorithm → List Nat → Nat → List Nat)
    (hHmacLen : ∀ alg s c, (hmac alg s c).length = alg.digestLength) :
    ∃ otp, safeValueForDate p timestampSec hmac = some otp := by
  dsimp [safeValueForDate, safeEffectiveCounter]
  cases p.timeBased with
  | false =>
    dsimp
    rw [ite_of_true (hHmacLen p.algorithm p.secret p.counter.toNat)]
    exact ⟨_, rfl⟩
  | true =>
    dsimp [swiftToUInt64]
    rw [ite_of_true hTs]
    dsimp
    rw [ite_of_true (hHmacLen p.algorithm p.secret (timestampSec.toNat / p.period))]
    exact ⟨_, rfl⟩

/-- **RFC 4226 / 6238 Output Range Invariant**:
    Every OTP produced by `safeValueForDate` is strictly less than `10 ^ p.digits`,
    and `10 ^ p.digits` fits cleanly in `UInt32` without floating-point `pow`. -/
theorem safe_otp_range_invariant (p : SafePassword) (timestampSec : Int)
    (hmac : Algorithm → List Nat → Nat → List Nat)
    (otp : Nat)
    (hres : safeValueForDate p timestampSec hmac = some otp) :
    otp < 10 ^ p.digits ∧ 0 < 10 ^ p.digits ∧ 10 ^ p.digits ≤ UINT32_MAX := by
  have hpow := pow10Table_valid_spec p.digits p.hDigitsLo p.hDigitsHi
  dsimp [safeValueForDate] at hres
  cases hctr : safeEffectiveCounter p timestampSec with
  | none =>
    rw [hctr] at hres
    cases hres
  | some c =>
    rw [hctr] at hres
    dsimp at hres
    split at hres
    · cases hres
      have hlt : rfc4226DynamicTruncate (hmac p.algorithm p.secret c) % pow10Table p.digits <
                 pow10Table p.digits :=
        Nat.mod_lt _ hpow.2.1
      rw [← hpow.1]
      exact ⟨hlt, hpow.2.1, hpow.2.2⟩
    · cases hres

/-! ## 7. Exact Zero-Padded Decimal Formatting Invariant -/

def formatDigitsRev : Nat → Nat → List Nat
  | _, 0 => []
  | n, k + 1 => (n % 10) :: formatDigitsRev (n / 10) k

def formatZeroPadded (otp digits : Nat) : List Nat :=
  (formatDigitsRev otp digits).reverse

def evalDigitsRev : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * evalDigitsRev ds

def evalDigits (ds : List Nat) : Nat :=
  evalDigitsRev ds.reverse

theorem formatDigitsRev_length (n k : Nat) :
    (formatDigitsRev n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ m ih =>
    dsimp [formatDigitsRev, List.length]
    rw [ih]

theorem formatZeroPadded_length (otp digits : Nat) :
    (formatZeroPadded otp digits).length = digits := by
  dsimp [formatZeroPadded]
  rw [List.length_reverse]
  exact formatDigitsRev_length otp digits

theorem formatDigitsRev_all_lt_10 (n k : Nat) :
    ∀ d, d ∈ formatDigitsRev n k → d < 10 := by
  induction k generalizing n with
  | zero =>
    intro d hd
    cases hd
  | succ m ih =>
    intro d hd
    dsimp [formatDigitsRev] at hd
    simp only [List.mem_cons] at hd
    cases hd with
    | inl heq => omega
    | inr hmem => exact ih (n / 10) d hmem

theorem formatZeroPadded_all_lt_10 (otp digits : Nat) :
    ∀ d, d ∈ formatZeroPadded otp digits → d < 10 := by
  intro d hd
  dsimp [formatZeroPadded] at hd
  rw [List.mem_reverse] at hd
  exact formatDigitsRev_all_lt_10 otp digits d hd

theorem evalDigitsRev_formatDigitsRev (k : Nat) :
    ∀ n, n < 10 ^ k → evalDigitsRev (formatDigitsRev n k) = n := by
  induction k with
  | zero =>
    intro n hn
    dsimp [formatDigitsRev, evalDigitsRev]
    have hpow : 10 ^ 0 = 1 := rfl
    omega
  | succ m ih =>
    intro n hn
    dsimp [formatDigitsRev, evalDigitsRev]
    rw [Nat.pow_succ] at hn
    have hdiv : n / 10 < 10 ^ m := by omega
    rw [ih (n / 10) hdiv]
    omega

/-- **Exact Formatting Correctness**:
    For every `otp < 10 ^ p.digits`, zero-padded decimal formatting produces exactly `p.digits`
    base-10 digits (`0..9`) whose decimal value equals `otp` losslessly. -/
theorem safe_otp_formatting_exact (p : SafePassword) (otp : Nat) (hlt : otp < 10 ^ p.digits) :
    (formatZeroPadded otp p.digits).length = p.digits ∧
    (∀ d, d ∈ formatZeroPadded otp p.digits → d < 10) ∧
    evalDigits (formatZeroPadded otp p.digits) = otp := by
  refine ⟨formatZeroPadded_length otp p.digits,
          formatZeroPadded_all_lt_10 otp p.digits, ?_⟩
  dsimp [evalDigits, formatZeroPadded]
  rw [List.reverse_reverse]
  exact evalDigitsRev_formatDigitsRev p.digits otp hlt

/-! ## 8. Hardened `alignmentSafeLoad` Bounds Guard -/

def safeAlignmentSafeLoadGuard (bufLen offset loadSize : Int) : Bool :=
  decide (0 ≤ bufLen ∧ isInt64 bufLen ∧
          0 ≤ offset ∧ isInt64 offset ∧
          0 ≤ loadSize ∧ isInt64 loadSize ∧
          offset ≤ bufLen - loadSize)

theorem safeAlignmentSafeLoadGuard_sound (bufLen offset loadSize : Int)
    (h : safeAlignmentSafeLoadGuard bufLen offset loadSize = true) :
    validSliceBounds bufLen offset loadSize := by
  dsimp [safeAlignmentSafeLoadGuard] at h
  have hp := of_decide_eq_true h
  dsimp [validSliceBounds, isInt64, INT64_MIN, INT64_MAX] at hp ⊢
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- **Refutation 7 (`Data.alignmentSafeLoad` Non-Zero `startIndex` Slice Trap)**:
    On a `Data` slice `parent[2..<6]` (`startIndex = 2, count = 4`), calling
    `alignmentSafeLoad(fromByteOffset: 0, as: UInt32.self)` passes Tofu's guard
    `4 >= 0 + 4` yet traps because `subdata(in: 0..<4)` violates `startIndex ≤ 0`. -/
theorem refute_alignmentSafeLoad_nonzero_startIndex_slice_traps :
    ∃ startIndex count offset loadSize : Int,
      startIndex = 2 ∧ count = 4 ∧ offset = 0 ∧ loadSize = 4 ∧
      tofuAlignmentSafeLoadGuard count offset loadSize = true ∧
      offset < startIndex := by
  exact ⟨2, 4, 0, 4, rfl, rfl, rfl, rfl, by decide, by omega⟩

/-- **Refutation 8 (HOTP `Int32.max` Increment Traps `Account.encode`)**:
    A valid HOTP account at `counter = Int32.max` (`2147483647`) encodes cleanly,
    yet tapping `NEXT` (`counter + 1 = 2147483648`) traps `Account.encode`. -/
theorem refute_hotp_int32max_next_traps_encode :
    ∃ a : TofuAccountModel,
      tofuUrlParseAccepted a ∧
      (∃ enc, tofuAccountEncode a = some enc) ∧
      tofuAccountEncode { a with counter := a.counter + 1 } = none := by
  refine ⟨{ algorithm := .sha1
            secret := [0x48, 0x65, 0x6c, 0x6c, 0x6f]
            digits := 6
            period := 30
            counter := 2147483647
            timeBased := false },
          by decide,
          ⟨{ algorithm := 0, digits := 6, counter := 2147483647, period := 30,
             timeBased := false, secret := [0x48, 0x65, 0x6c, 0x6c, 0x6f] },
           by decide⟩,
          by decide⟩

/-- Truncating-remainder model of `Password.timeIntervalRemainingForDate` (`Password.swift:74`). -/
def tofuTimeRemainingTrunc (t p : Int) : Int :=
  let rem := if 0 ≤ t then t % p else -((-t) % p)
  p - rem

/-- **Refutation 9 (Pre-1970 Negative Timestamp Causes `timeIntervalRemainingForDate > period`)**:
    For `t = -1, p = 30`, Swift's `truncatingRemainder` yields `-1`, so `30 - (-1) = 31 > 30`
    (`progress = 31/30 > 1.0`). -/
theorem refute_timeIntervalRemaining_negative_exceeds_period :
    tofuTimeRemainingTrunc (-1) 30 = 31 ∧ tofuTimeRemainingTrunc (-1) 30 > 30 := by
  decide

/-- Hardened non-negative timestamp remaining interval satisfies `0 < rem ≤ period`. -/
def safeTimeRemaining (timestampSec period : Nat) : Nat :=
  period - (timestampSec % period)

theorem safeTimeRemaining_bounds (timestampSec period : Nat) (hp : 0 < period) :
    0 < safeTimeRemaining timestampSec period ∧
    safeTimeRemaining timestampSec period ≤ period := by
  dsimp [safeTimeRemaining]
  have hlt : timestampSec % period < period := Nat.mod_lt timestampSec hp
  exact ⟨by omega, by omega⟩

end TofuVerify.OtpArithmetic
