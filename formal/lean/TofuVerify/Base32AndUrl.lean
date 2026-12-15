-- SPDX-License-Identifier: ISC
/-
  TofuVerify/Base32AndUrl.lean

  Formal verification of Tofu's Base32 decoder (`Tofu/Extensions/Data.swift`)
  versus RFC 4648 canonical Base32, and Tofu's `Account.init?(url:)` query-item
  fold parser (`Tofu/Models/Account.swift`) versus a hardened strict parser.

  Proves:
    1. Tofu's Base32 decoder is NOT injective (non-canonical trailing-bit collision).
    2. Tofu's Base32 decoder accepts unbounded `8 * k` padding (`paddingCount = 8`
       producing empty secret, `paddingCount = 14` excessive padding).
    3. Exact equivalence between 5-bit bitwise packing (`<<<`, `>>>`, `|||`) and
       linear arithmetic.
    4. Hardened RFC 4648 canonical Base32 enforces `paddingCount ∈ {0, 1, 3, 4, 6}`,
       zero trailing bits, exact round-trip (`decode (encode bs) = some bs` and
       `decode cs = some bs → encode bs = cs`), and strict injectivity!
    5. Tofu's `Account.init?(url:)` exhibits the algorithm-sticky differential
       (`[SHA256, SHA1]` stays `.sha256`), accepts `http://totp/...`, silently
       downgrades lowercase/unknown algorithms to `.sha1`, ignores invalid trailing
       secrets, and defaults missing HOTP counter to `0`.
    6. Hardened URL parser rejects non-`otpauth` schemes, duplicate keys, unknown
       algorithms, and enforces all RFC 4226 / 6238 / 4648 invariants.
-/

import TofuVerify.OtpArithmetic

namespace TofuVerify.Base32AndUrl

open TofuVerify.OtpArithmetic

/-! ## 1. Base32 Alphabet & Tofu's Exact Decoder (`Data.swift:16-93`) -/

inductive DecodedByte where
  | valid (v : Nat)
  | invalid
  | padding
  deriving DecidableEq, Repr

def PADDING_BYTE : Nat := 61 -- ASCII '='

def decodeBase32Byte (b : Nat) : DecodedByte :=
  if b = PADDING_BYTE then .padding
  else if 65 ≤ b ∧ b < 91 then .valid (b - 65)
  else if 50 ≤ b ∧ b < 56 then .valid (26 + (b - 50))
  else .invalid

def encodeBase32Val (v : Nat) : Nat :=
  if v < 26 then 65 + v else 50 + (v - 26)

theorem decodeBase32Byte_padding : decodeBase32Byte PADDING_BYTE = .padding := by
  decide

theorem decodeBase32Byte_encodeBase32Val :
    ∀ v : Nat, v < 32 → decodeBase32Byte (encodeBase32Val v) = .valid v := by
  have hall : allPow2 5 0 (fun v => decide (decodeBase32Byte (encodeBase32Val v) = .valid v)) = true := by
    decide
  intro v hv
  exact of_decide_eq_true (allPow2_sound 5 0 _ hall v (Nat.zero_le v) hv)

theorem decodeBase32Byte_valid_inv (b v : Nat) (h : decodeBase32Byte b = .valid v) :
    v < 32 ∧ encodeBase32Val v = b ∧ b ≠ PADDING_BYTE := by
  dsimp [decodeBase32Byte] at h
  by_cases h61 : b = PADDING_BYTE
  · rw [ite_of_true h61] at h; cases h
  · rw [ite_of_false h61] at h
    by_cases hAZ : 65 ≤ b ∧ b < 91
    · rw [ite_of_true hAZ] at h
      cases h
      refine ⟨by omega, ?_, h61⟩
      dsimp [encodeBase32Val]
      have hlt : b - 65 < 26 := by omega
      rw [ite_of_true hlt]
      omega
    · rw [ite_of_false hAZ] at h
      by_cases h27 : 50 ≤ b ∧ b < 56
      · rw [ite_of_true h27] at h
        cases h
        refine ⟨by omega, ?_, h61⟩
        dsimp [encodeBase32Val]
        have hge : ¬ (26 + (b - 50) < 26) := by omega
        rw [ite_of_false hge]
        omega
      · rw [ite_of_false h27] at h; cases h

/-! ### Exact Equivalence of Bitwise 5-Bit Packing and Linear Arithmetic -/

theorem b32_pack_byte0_equiv :
    ∀ v0 v1 : Nat, v0 < 32 → v1 < 32 →
      (((v0 <<< 3) &&& 0xff) ||| (v1 >>> 2)) = v0 * 8 + v1 / 4 := by
  have hall :
      allPow2 5 0 (fun v0 =>
        allPow2 5 0 (fun v1 =>
          decide ((((v0 <<< 3) &&& 0xff) ||| (v1 >>> 2)) = v0 * 8 + v1 / 4))) = true := by
    decide
  intro v0 v1 hv0 hv1
  have h0 := allPow2_sound 5 0 _ hall v0 (Nat.zero_le v0) hv0
  have h1 := allPow2_sound 5 0 _ h0 v1 (Nat.zero_le v1) hv1
  exact of_decide_eq_true h1

theorem b32_shift_rem_equiv :
    (∀ v : Nat, v < 32 → ((v <<< 6) &&& 0xff) = (v % 4) * 64) ∧
    (∀ v : Nat, v < 32 → ((v <<< 4) &&& 0xff) = (v % 16) * 16) ∧
    (∀ v : Nat, v < 32 → ((v <<< 7) &&& 0xff) = (v % 2) * 128) ∧
    (∀ v : Nat, v < 32 → ((v <<< 5) &&& 0xff) = (v % 8) * 32) := by
  have h1 : allPow2 5 0 (fun v => decide (((v <<< 6) &&& 0xff) = (v % 4) * 64)) = true := by decide
  have h2 : allPow2 5 0 (fun v => decide (((v <<< 4) &&& 0xff) = (v % 16) * 16)) = true := by decide
  have h3 : allPow2 5 0 (fun v => decide (((v <<< 7) &&& 0xff) = (v % 2) * 128)) = true := by decide
  have h4 : allPow2 5 0 (fun v => decide (((v <<< 5) &&& 0xff) = (v % 8) * 32)) = true := by decide
  exact ⟨fun v hv => of_decide_eq_true (allPow2_sound 5 0 _ h1 v (Nat.zero_le v) hv),
         fun v hv => of_decide_eq_true (allPow2_sound 5 0 _ h2 v (Nat.zero_le v) hv),
         fun v hv => of_decide_eq_true (allPow2_sound 5 0 _ h3 v (Nat.zero_le v) hv),
         fun v hv => of_decide_eq_true (allPow2_sound 5 0 _ h4 v (Nat.zero_le v) hv)⟩

/-! ### Tofu's Stateful Base32 Decoder Loop -/

structure TofuB32LoopState where
  decodedRev     : List Nat
  decodedByte    : Nat
  characterCount : Nat
  paddingCount   : Nat
  index          : Nat
  deriving DecidableEq, Repr

def tofuB32Step (st : TofuB32LoopState) (encodedByte : Nat) : Option TofuB32LoopState :=
  match decodeBase32Byte encodedByte with
  | .invalid => none
  | .padding =>
      some { st with paddingCount := st.paddingCount + 1 }
  | .valid v =>
      if st.paddingCount > 0 then none
      else
        let c := st.characterCount + 1
        let i := st.index + 1
        match st.index % 8 with
        | 0 => some { decodedRev := st.decodedRev
                      decodedByte := (v <<< 3) &&& 0xff
                      characterCount := c, paddingCount := 0, index := i }
        | 1 => some { decodedRev := (st.decodedByte ||| (v >>> 2)) :: st.decodedRev
                      decodedByte := (v <<< 6) &&& 0xff
                      characterCount := c, paddingCount := 0, index := i }
        | 2 => some { decodedRev := st.decodedRev
                      decodedByte := st.decodedByte ||| ((v <<< 1) &&& 0xff)
                      characterCount := c, paddingCount := 0, index := i }
        | 3 => some { decodedRev := (st.decodedByte ||| (v >>> 4)) :: st.decodedRev
                      decodedByte := (v <<< 4) &&& 0xff
                      characterCount := c, paddingCount := 0, index := i }
        | 4 => some { decodedRev := (st.decodedByte ||| (v >>> 1)) :: st.decodedRev
                      decodedByte := (v <<< 7) &&& 0xff
                      characterCount := c, paddingCount := 0, index := i }
        | 5 => some { decodedRev := st.decodedRev
                      decodedByte := st.decodedByte ||| ((v <<< 2) &&& 0xff)
                      characterCount := c, paddingCount := 0, index := i }
        | 6 => some { decodedRev := (st.decodedByte ||| (v >>> 3)) :: st.decodedRev
                      decodedByte := (v <<< 5) &&& 0xff
                      characterCount := c, paddingCount := 0, index := i }
        | _ => some { decodedRev := (st.decodedByte ||| v) :: st.decodedRev
                      decodedByte := 0
                      characterCount := c, paddingCount := 0, index := i }

def tofuB32Loop : TofuB32LoopState → List Nat → Option TofuB32LoopState
  | st, [] => some st
  | st, b :: bs =>
      match tofuB32Step st b with
      | none => none
      | some st' => tofuB32Loop st' bs

def tofuCharCountValid (c : Nat) : Bool :=
  let r := c % 8
  r == 0 || r == 2 || r == 4 || r == 5 || r == 7

def tofuPadCountValid (c p : Nat) : Bool :=
  p == 0 || (c + p) % 8 == 0

/-- Exact model of `Data(base32Encoded:)` (`Data.swift:29-93`). -/
def tofuBase32Decode (input : List Nat) : Option (List Nat) :=
  let init : TofuB32LoopState :=
    { decodedRev := [], decodedByte := 0, characterCount := 0, paddingCount := 0, index := 0 }
  match tofuB32Loop init input with
  | none => none
  | some st =>
      if tofuCharCountValid st.characterCount && tofuPadCountValid st.characterCount st.paddingCount then
        some st.decodedRev.reverse
      else
        none

/-! ## 2. Refutation Theorems Against Tofu's Base32 Decoder -/

/-- ASCII `"MY======"` (canonical encoding of `"f"` = `[102]`, trailing 2 bits = `00`). -/
def b32_MY_padded : List Nat := [77, 89, 61, 61, 61, 61, 61, 61]

/-- ASCII `"MZ======"` (non-canonical encoding of `"f"`, trailing 2 bits = `01 ≠ 00`). -/
def b32_MZ_padded : List Nat := [77, 90, 61, 61, 61, 61, 61, 61]

/-- ASCII `"M2======"` (non-canonical encoding of `"f"`, trailing 2 bits = `10 ≠ 00`). -/
def b32_M2_padded : List Nat := [77, 50, 61, 61, 61, 61, 61, 61]

/-- ASCII `"M3======"` (non-canonical encoding of `"f"`, trailing 2 bits = `11 ≠ 00`). -/
def b32_M3_padded : List Nat := [77, 51, 61, 61, 61, 61, 61, 61]

/-- **Refutation 1 (Non-Injectivity via Unchecked Trailing Bits)**:
    Tofu's Base32 decoder accepts distinct equal-length strings `"MY======"`, `"MZ======"`,
    `"M2======"`, and `"M3======"`, decoding all four to the identical byte `[102]` (`"f"`). -/
theorem refute_tofuBase32_not_injective_trailing_bits :
    ∃ s1 s2 : List Nat,
      s1 ≠ s2 ∧
      s1.length = s2.length ∧
      tofuBase32Decode s1 = some [102] ∧
      tofuBase32Decode s2 = some [102] := by
  exact ⟨b32_MY_padded, b32_MZ_padded, by decide, by decide, by decide, by decide⟩

/-- **Refutation 2 (`paddingCount = 8` Empty-Secret Acceptance)**:
    `"========"` passes `characterCount % 8 == 0` and `(0 + 8) % 8 == 0`,
    returning `some []` (bypassing `secretField.text!.count > 0` in manual creation!). -/
theorem refute_tofuBase32_accepts_padding8_empty :
    tofuBase32Decode (List.replicate 8 PADDING_BYTE) = some [] := by
  decide

/-- **Refutation 3 (`paddingCount = 14` Excessive Padding Acceptance)**:
    `"MY=============="` (2 data chars + 14 `'='` chars) satisfies `(2 + 14) % 8 == 0`,
    so Tofu accepts 14 padding characters despite RFC 4648 forbidding `paddingCount > 6`. -/
theorem refute_tofuBase32_accepts_padding14_excessive :
    tofuBase32Decode ([77, 89] ++ List.replicate 14 PADDING_BYTE) = some [102] := by
  decide

/-- Helper lemma: feeding `m` padding bytes accumulates `paddingCount + m`. -/
theorem tofuB32Loop_replicate_padding (m : Nat) :
    ∀ st : TofuB32LoopState,
      tofuB32Loop st (List.replicate m PADDING_BYTE) =
        some { st with paddingCount := st.paddingCount + m } := by
  induction m with
  | zero =>
    intro st
    rw [List.replicate_zero]
    cases st
    rfl
  | succ k ih =>
    intro st
    rw [List.replicate_succ]
    dsimp [tofuB32Loop, tofuB32Step]
    rw [decodeBase32Byte_padding]
    dsimp
    rw [ih]
    have h : st.paddingCount + 1 + k = st.paddingCount + (k + 1) := by omega
    rw [h]

/-- **Refutation 4 (Unbounded `8 * k` Padding Family)**:
    For EVERY `k : Nat`, Tofu accepts `8 * k` consecutive `'='` characters as valid Base32
    decoding to the empty secret `[]`. -/
theorem refute_tofuBase32_unbounded_padding_family (k : Nat) :
    tofuBase32Decode (List.replicate (8 * k) PADDING_BYTE) = some [] := by
  dsimp [tofuBase32Decode]
  rw [tofuB32Loop_replicate_padding]
  dsimp [tofuCharCountValid, tofuPadCountValid]
  simp

/-! ## 3. Hardened RFC 4648 Canonical Base32 Encoder & Decoder -/

/-- RFC 4648 canonical uppercase padded Base32 encoder (5-byte blocks → 8-char blocks). -/
def canonicalBase32Encode : List Nat → List Nat
  | [] => []
  | [b0] =>
      [ encodeBase32Val (b0 / 8),
        encodeBase32Val ((b0 % 8) * 4),
        PADDING_BYTE, PADDING_BYTE, PADDING_BYTE,
        PADDING_BYTE, PADDING_BYTE, PADDING_BYTE ]
  | [b0, b1] =>
      [ encodeBase32Val (b0 / 8),
        encodeBase32Val ((b0 % 8) * 4 + b1 / 64),
        encodeBase32Val ((b1 / 2) % 32),
        encodeBase32Val ((b1 % 2) * 16),
        PADDING_BYTE, PADDING_BYTE, PADDING_BYTE, PADDING_BYTE ]
  | [b0, b1, b2] =>
      [ encodeBase32Val (b0 / 8),
        encodeBase32Val ((b0 % 8) * 4 + b1 / 64),
        encodeBase32Val ((b1 / 2) % 32),
        encodeBase32Val ((b1 % 2) * 16 + b2 / 16),
        encodeBase32Val ((b2 % 16) * 2),
        PADDING_BYTE, PADDING_BYTE, PADDING_BYTE ]
  | [b0, b1, b2, b3] =>
      [ encodeBase32Val (b0 / 8),
        encodeBase32Val ((b0 % 8) * 4 + b1 / 64),
        encodeBase32Val ((b1 / 2) % 32),
        encodeBase32Val ((b1 % 2) * 16 + b2 / 16),
        encodeBase32Val ((b2 % 16) * 2 + b3 / 128),
        encodeBase32Val ((b3 / 4) % 32),
        encodeBase32Val ((b3 % 4) * 8),
        PADDING_BYTE ]
  | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
      encodeBase32Val (b0 / 8) ::
      encodeBase32Val ((b0 % 8) * 4 + b1 / 64) ::
      encodeBase32Val ((b1 / 2) % 32) ::
      encodeBase32Val ((b1 % 2) * 16 + b2 / 16) ::
      encodeBase32Val ((b2 % 16) * 2 + b3 / 128) ::
      encodeBase32Val ((b3 / 4) % 32) ::
      encodeBase32Val ((b3 % 4) * 8 + b4 / 32) ::
      encodeBase32Val (b4 % 32) ::
      canonicalBase32Encode rest

/-- Hardened RFC 4648 canonical Base32 decoder:
    enforces 8-byte blocks, `paddingCount ∈ {0, 1, 3, 4, 6}` ONLY in the final block,
    and strict zero trailing bits (`v1 % 4 = 0`, `v3 % 16 = 0`, `v4 % 2 = 0`, `v6 % 8 = 0`). -/
def canonicalBase32Decode : List Nat → Option (List Nat)
  | [] => some []
  | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest =>
      match decodeBase32Byte x0 with
      | .valid v0 =>
        match decodeBase32Byte x1 with
        | .valid v1 =>
          match decodeBase32Byte x2 with
          | .padding =>
            if x3 = PADDING_BYTE ∧ x4 = PADDING_BYTE ∧ x5 = PADDING_BYTE ∧
               x6 = PADDING_BYTE ∧ x7 = PADDING_BYTE ∧ rest = [] ∧ v1 % 4 = 0 then
              some [v0 * 8 + v1 / 4]
            else none
          | .valid v2 =>
            match decodeBase32Byte x3 with
            | .valid v3 =>
              match decodeBase32Byte x4 with
              | .padding =>
                if x5 = PADDING_BYTE ∧ x6 = PADDING_BYTE ∧ x7 = PADDING_BYTE ∧
                   rest = [] ∧ v3 % 16 = 0 then
                  some [v0 * 8 + v1 / 4, (v1 % 4) * 64 + v2 * 2 + v3 / 16]
                else none
              | .valid v4 =>
                match decodeBase32Byte x5 with
                | .padding =>
                  if x6 = PADDING_BYTE ∧ x7 = PADDING_BYTE ∧ rest = [] ∧ v4 % 2 = 0 then
                    some [v0 * 8 + v1 / 4, (v1 % 4) * 64 + v2 * 2 + v3 / 16,
                          (v3 % 16) * 16 + v4 / 2]
                  else none
                | .valid v5 =>
                  match decodeBase32Byte x6 with
                  | .valid v6 =>
                    match decodeBase32Byte x7 with
                    | .padding =>
                      if rest = [] ∧ v6 % 8 = 0 then
                        some [v0 * 8 + v1 / 4, (v1 % 4) * 64 + v2 * 2 + v3 / 16,
                              (v3 % 16) * 16 + v4 / 2, (v4 % 2) * 128 + v5 * 4 + v6 / 8]
                      else none
                    | .valid v7 =>
                      match canonicalBase32Decode rest with
                      | none => none
                      | some tail =>
                        some ( (v0 * 8 + v1 / 4) ::
                               ((v1 % 4) * 64 + v2 * 2 + v3 / 16) ::
                               ((v3 % 16) * 16 + v4 / 2) ::
                               ((v4 % 2) * 128 + v5 * 4 + v6 / 8) ::
                               ((v6 % 8) * 32 + v7) :: tail )
                    | .invalid => none
                  | _ => none
                | .invalid => none
              | .invalid => none
            | _ => none
          | .invalid => none
        | _ => none
      | _ => none
  | _ => none

/-- RFC 4648 Section 10 test vectors & rejection of Tofu's invalid witnesses. -/
theorem canonicalBase32_rfc4648_vectors_and_rejections :
    canonicalBase32Decode [] = some [] ∧
    canonicalBase32Decode b32_MY_padded = some [102] ∧
    canonicalBase32Decode b32_MZ_padded = none ∧
    canonicalBase32Decode (List.replicate 8 PADDING_BYTE) = none ∧
    canonicalBase32Decode ([77, 89] ++ List.replicate 14 PADDING_BYTE) = none ∧
    canonicalBase32Decode [77, 90, 88, 81, 61, 61, 61, 61] = some [102, 111] ∧
    canonicalBase32Decode [77, 90, 88, 87, 54, 61, 61, 61] = some [102, 111, 111] ∧
    canonicalBase32Decode [77, 90, 88, 87, 54, 89, 81, 61] = some [102, 111, 111, 98] ∧
    canonicalBase32Decode [77, 90, 88, 87, 54, 89, 84, 66] = some [102, 111, 111, 98, 97] := by
  decide

/-- 4-way trailing-bit collision in Tofu (`MY = MZ = M2 = M3 -> [102]`) vs
    unique canonical acceptance (`MY` only) in `canonicalBase32Decode`. -/
theorem refute_tofuBase32_four_way_collision :
    tofuBase32Decode b32_MY_padded = some [102] ∧
    tofuBase32Decode b32_MZ_padded = some [102] ∧
    tofuBase32Decode b32_M2_padded = some [102] ∧
    tofuBase32Decode b32_M3_padded = some [102] ∧
    canonicalBase32Decode b32_MY_padded = some [102] ∧
    canonicalBase32Decode b32_MZ_padded = none ∧
    canonicalBase32Decode b32_M2_padded = none ∧
    canonicalBase32Decode b32_M3_padded = none := by
  decide

/-! ### Padding Count Invariant (`paddingCount ∈ {0, 1, 3, 4, 6}`) -/

def countPadding : List Nat → Nat
  | [] => 0
  | b :: bs => (if b = PADDING_BYTE then 1 else 0) + countPadding bs

theorem decodeBase32Byte_padding_eq (b : Nat) (h : decodeBase32Byte b = .padding) :
    b = PADDING_BYTE := by
  dsimp [decodeBase32Byte] at h
  split at h
  · assumption
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h

theorem canonicalBase32_padding_aux (n : Nat) :
    ∀ cs bs : List Nat, cs.length ≤ n →
      canonicalBase32Decode cs = some bs →
      countPadding cs = 0 ∨ countPadding cs = 1 ∨ countPadding cs = 3 ∨
      countPadding cs = 4 ∨ countPadding cs = 6 := by
  induction n with
  | zero =>
    intro cs bs hlen _
    cases cs with
    | nil => left; rfl
    | cons _ _ => dsimp [List.length] at hlen; omega
  | succ m ih =>
    intro cs
    match cs with
    | [] => intro _ _ _; left; rfl
    | [_] | [_, _] | [_, _, _] | [_, _, _, _]
    | [_, _, _, _, _] | [_, _, _, _, _, _]
    | [_, _, _, _, _, _, _] =>
      intro _ _ hdec; dsimp [canonicalBase32Decode] at hdec; cases hdec
    | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest =>
      intro bs hlen hdec
      dsimp [canonicalBase32Decode] at hdec
      cases h0 : decodeBase32Byte x0 with
      | invalid => rw [h0] at hdec; cases hdec
      | padding => rw [h0] at hdec; cases hdec
      | valid v0 =>
        rw [h0] at hdec; dsimp at hdec
        have hn0 := (decodeBase32Byte_valid_inv x0 v0 h0).2.2
        cases h1 : decodeBase32Byte x1 with
        | invalid => rw [h1] at hdec; cases hdec
        | padding => rw [h1] at hdec; cases hdec
        | valid v1 =>
          rw [h1] at hdec; dsimp at hdec
          have hn1 := (decodeBase32Byte_valid_inv x1 v1 h1).2.2
          cases h2 : decodeBase32Byte x2 with
          | invalid => rw [h2] at hdec; cases hdec
          | padding =>
            rw [h2] at hdec; dsimp at hdec
            have hp2 := decodeBase32Byte_padding_eq x2 h2
            split at hdec
            · rename_i hc
              have ⟨h3, h4, h5, h6, h7, hrest, _⟩ := hc
              rw [hp2, h3, h4, h5, h6, h7, hrest]
              dsimp [countPadding]
              rw [ite_of_false hn0, ite_of_false hn1]
              right; right; right; right; simp
            · cases hdec
          | valid v2 =>
            rw [h2] at hdec; dsimp at hdec
            have hn2 := (decodeBase32Byte_valid_inv x2 v2 h2).2.2
            cases h3 : decodeBase32Byte x3 with
            | invalid => rw [h3] at hdec; cases hdec
            | padding => rw [h3] at hdec; cases hdec
            | valid v3 =>
              rw [h3] at hdec; dsimp at hdec
              have hn3 := (decodeBase32Byte_valid_inv x3 v3 h3).2.2
              cases h4 : decodeBase32Byte x4 with
              | invalid => rw [h4] at hdec; cases hdec
              | padding =>
                rw [h4] at hdec; dsimp at hdec
                have hp4 := decodeBase32Byte_padding_eq x4 h4
                split at hdec
                · rename_i hc
                  have ⟨h5, h6, h7, hrest, _⟩ := hc
                  rw [hp4, h5, h6, h7, hrest]
                  dsimp [countPadding]
                  rw [ite_of_false hn0, ite_of_false hn1, ite_of_false hn2, ite_of_false hn3]
                  right; right; right; left; simp
                · cases hdec
              | valid v4 =>
                rw [h4] at hdec; dsimp at hdec
                have hn4 := (decodeBase32Byte_valid_inv x4 v4 h4).2.2
                cases h5 : decodeBase32Byte x5 with
                | invalid => rw [h5] at hdec; cases hdec
                | padding =>
                  rw [h5] at hdec; dsimp at hdec
                  have hp5 := decodeBase32Byte_padding_eq x5 h5
                  split at hdec
                  · rename_i hc
                    have ⟨h6, h7, hrest, _⟩ := hc
                    rw [hp5, h6, h7, hrest]
                    dsimp [countPadding]
                    rw [ite_of_false hn0, ite_of_false hn1, ite_of_false hn2, ite_of_false hn3, ite_of_false hn4]
                    right; right; left; simp
                  · cases hdec
                | valid v5 =>
                  rw [h5] at hdec; dsimp at hdec
                  have hn5 := (decodeBase32Byte_valid_inv x5 v5 h5).2.2
                  cases h6 : decodeBase32Byte x6 with
                  | invalid => rw [h6] at hdec; cases hdec
                  | padding => rw [h6] at hdec; cases hdec
                  | valid v6 =>
                    rw [h6] at hdec; dsimp at hdec
                    have hn6 := (decodeBase32Byte_valid_inv x6 v6 h6).2.2
                    cases h7 : decodeBase32Byte x7 with
                    | invalid => rw [h7] at hdec; cases hdec
                    | padding =>
                      rw [h7] at hdec; dsimp at hdec
                      have hp7 := decodeBase32Byte_padding_eq x7 h7
                      split at hdec
                      · rename_i hc
                        have ⟨hrest, _⟩ := hc
                        rw [hp7, hrest]
                        dsimp [countPadding]
                        rw [ite_of_false hn0, ite_of_false hn1, ite_of_false hn2, ite_of_false hn3,
                            ite_of_false hn4, ite_of_false hn5, ite_of_false hn6]
                        right; left; simp
                      · cases hdec
                    | valid v7 =>
                      rw [h7] at hdec; dsimp at hdec
                      have hn7 := (decodeBase32Byte_valid_inv x7 v7 h7).2.2
                      cases hrest : canonicalBase32Decode rest with
                      | none => rw [hrest] at hdec; cases hdec
                      | some tail =>
                        dsimp [List.length] at hlen
                        have hih := ih rest tail (by omega) hrest
                        dsimp [countPadding]
                        rw [ite_of_false hn0, ite_of_false hn1, ite_of_false hn2, ite_of_false hn3,
                            ite_of_false hn4, ite_of_false hn5, ite_of_false hn6, ite_of_false hn7]
                        simp only [Nat.zero_add]
                        exact hih

/-- **Canonical Padding Theorem**:
    Every input accepted by `canonicalBase32Decode` has total `'='` padding count
    strictly in `{0, 1, 3, 4, 6}`. -/
theorem canonicalBase32_padding_in_rfc4648_set (cs bs : List Nat)
    (h : canonicalBase32Decode cs = some bs) :
    countPadding cs = 0 ∨ countPadding cs = 1 ∨ countPadding cs = 3 ∨
    countPadding cs = 4 ∨ countPadding cs = 6 :=
  canonicalBase32_padding_aux cs.length cs bs (Nat.le_refl _) h

/-! ### Exact Round-Trip & Injectivity Theorems for Canonical Base32 -/

theorem canonicalBase32_decode_encode_aux (n : Nat) :
    ∀ bs : List Nat, bs.length ≤ n →
      (∀ b, b ∈ bs → b < 256) →
      canonicalBase32Decode (canonicalBase32Encode bs) = some bs := by
  induction n with
  | zero =>
    intro bs hlen _
    cases bs with
    | nil => rfl
    | cons _ _ => dsimp [List.length] at hlen; omega
  | succ m ih =>
    intro bs
    match bs with
    | [] => intro _ _; rfl
    | [b0] =>
      intro _ hbytes
      have hb0 : b0 < 256 := hbytes b0 (by simp)
      dsimp [canonicalBase32Encode, canonicalBase32Decode]
      rw [decodeBase32Byte_encodeBase32Val (b0 / 8) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b0 % 8) * 4) (by omega)]
      rw [decodeBase32Byte_padding]
      dsimp
      have hc :
          PADDING_BYTE = PADDING_BYTE ∧ PADDING_BYTE = PADDING_BYTE ∧
          PADDING_BYTE = PADDING_BYTE ∧ PADDING_BYTE = PADDING_BYTE ∧
          PADDING_BYTE = PADDING_BYTE ∧ ([] : List Nat) = [] ∧
          ((b0 % 8) * 4) % 4 = 0 :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩
      rw [ite_of_true hc]
      have heq0 : b0 / 8 * 8 + (b0 % 8) * 4 / 4 = b0 := by omega
      rw [heq0]
    | [b0, b1] =>
      intro _ hbytes
      have hb0 : b0 < 256 := hbytes b0 (by simp)
      have hb1 : b1 < 256 := hbytes b1 (by simp)
      dsimp [canonicalBase32Encode, canonicalBase32Decode]
      rw [decodeBase32Byte_encodeBase32Val (b0 / 8) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b0 % 8) * 4 + b1 / 64) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b1 / 2) % 32) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b1 % 2) * 16) (by omega)]
      rw [decodeBase32Byte_padding]
      dsimp
      have hc :
          PADDING_BYTE = PADDING_BYTE ∧ PADDING_BYTE = PADDING_BYTE ∧
          PADDING_BYTE = PADDING_BYTE ∧ ([] : List Nat) = [] ∧
          ((b1 % 2) * 16) % 16 = 0 :=
        ⟨rfl, rfl, rfl, rfl, by omega⟩
      rw [ite_of_true hc]
      have heq0 : b0 / 8 * 8 + ((b0 % 8) * 4 + b1 / 64) / 4 = b0 := by omega
      have heq1 : ((b0 % 8) * 4 + b1 / 64) % 4 * 64 + ((b1 / 2) % 32) * 2 + (b1 % 2) * 16 / 16 = b1 := by omega
      rw [heq0, heq1]
    | [b0, b1, b2] =>
      intro _ hbytes
      have hb0 : b0 < 256 := hbytes b0 (by simp)
      have hb1 : b1 < 256 := hbytes b1 (by simp)
      have hb2 : b2 < 256 := hbytes b2 (by simp)
      dsimp [canonicalBase32Encode, canonicalBase32Decode]
      rw [decodeBase32Byte_encodeBase32Val (b0 / 8) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b0 % 8) * 4 + b1 / 64) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b1 / 2) % 32) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b1 % 2) * 16 + b2 / 16) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b2 % 16) * 2) (by omega)]
      rw [decodeBase32Byte_padding]
      dsimp
      have hc :
          PADDING_BYTE = PADDING_BYTE ∧ PADDING_BYTE = PADDING_BYTE ∧
          ([] : List Nat) = [] ∧ ((b2 % 16) * 2) % 2 = 0 :=
        ⟨rfl, rfl, rfl, by omega⟩
      rw [ite_of_true hc]
      have heq0 : b0 / 8 * 8 + ((b0 % 8) * 4 + b1 / 64) / 4 = b0 := by omega
      have heq1 : ((b0 % 8) * 4 + b1 / 64) % 4 * 64 + ((b1 / 2) % 32) * 2 + ((b1 % 2) * 16 + b2 / 16) / 16 = b1 := by omega
      have heq2 : ((b1 % 2) * 16 + b2 / 16) % 16 * 16 + (b2 % 16) * 2 / 2 = b2 := by omega
      rw [heq0, heq1, heq2]
    | [b0, b1, b2, b3] =>
      intro _ hbytes
      have hb0 : b0 < 256 := hbytes b0 (by simp)
      have hb1 : b1 < 256 := hbytes b1 (by simp)
      have hb2 : b2 < 256 := hbytes b2 (by simp)
      have hb3 : b3 < 256 := hbytes b3 (by simp)
      dsimp [canonicalBase32Encode, canonicalBase32Decode]
      rw [decodeBase32Byte_encodeBase32Val (b0 / 8) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b0 % 8) * 4 + b1 / 64) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b1 / 2) % 32) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b1 % 2) * 16 + b2 / 16) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b2 % 16) * 2 + b3 / 128) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b3 / 4) % 32) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b3 % 4) * 8) (by omega)]
      rw [decodeBase32Byte_padding]
      dsimp
      have hc : ([] : List Nat) = [] ∧ ((b3 % 4) * 8) % 8 = 0 := ⟨rfl, by omega⟩
      rw [ite_of_true hc]
      have heq0 : b0 / 8 * 8 + ((b0 % 8) * 4 + b1 / 64) / 4 = b0 := by omega
      have heq1 : ((b0 % 8) * 4 + b1 / 64) % 4 * 64 + ((b1 / 2) % 32) * 2 + ((b1 % 2) * 16 + b2 / 16) / 16 = b1 := by omega
      have heq2 : ((b1 % 2) * 16 + b2 / 16) % 16 * 16 + ((b2 % 16) * 2 + b3 / 128) / 2 = b2 := by omega
      have heq3 : ((b2 % 16) * 2 + b3 / 128) % 2 * 128 + ((b3 / 4) % 32) * 4 + (b3 % 4) * 8 / 8 = b3 := by omega
      rw [heq0, heq1, heq2, heq3]
    | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
      intro hlen hbytes
      have hb0 : b0 < 256 := hbytes b0 (by simp)
      have hb1 : b1 < 256 := hbytes b1 (by simp)
      have hb2 : b2 < 256 := hbytes b2 (by simp)
      have hb3 : b3 < 256 := hbytes b3 (by simp)
      have hb4 : b4 < 256 := hbytes b4 (by simp)
      dsimp [List.length] at hlen
      have hrestBytes : ∀ b, b ∈ rest → b < 256 := fun b hb => hbytes b (by simp [hb])
      have hih := ih rest (by omega) hrestBytes
      dsimp [canonicalBase32Encode, canonicalBase32Decode]
      rw [decodeBase32Byte_encodeBase32Val (b0 / 8) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b0 % 8) * 4 + b1 / 64) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b1 / 2) % 32) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b1 % 2) * 16 + b2 / 16) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b2 % 16) * 2 + b3 / 128) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b3 / 4) % 32) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val ((b3 % 4) * 8 + b4 / 32) (by omega)]
      rw [decodeBase32Byte_encodeBase32Val (b4 % 32) (by omega)]
      dsimp
      rw [hih]
      dsimp
      have heq0 : b0 / 8 * 8 + ((b0 % 8) * 4 + b1 / 64) / 4 = b0 := by omega
      have heq1 : ((b0 % 8) * 4 + b1 / 64) % 4 * 64 + ((b1 / 2) % 32) * 2 + ((b1 % 2) * 16 + b2 / 16) / 16 = b1 := by omega
      have heq2 : ((b1 % 2) * 16 + b2 / 16) % 16 * 16 + ((b2 % 16) * 2 + b3 / 128) / 2 = b2 := by omega
      have heq3 : ((b2 % 16) * 2 + b3 / 128) % 2 * 128 + ((b3 / 4) % 32) * 4 + ((b3 % 4) * 8 + b4 / 32) / 8 = b3 := by omega
      have heq4 : ((b3 % 4) * 8 + b4 / 32) % 8 * 32 + b4 % 32 = b4 := by omega
      rw [heq0, heq1, heq2, heq3, heq4]

/-- **Canonical Base32 Round-Trip Theorem (`decode ∘ encode = id`)**:
    For EVERY byte sequence `bs` (`∀ b ∈ bs, b < 256`), encoding and decoding
    recovers `bs` losslessly. -/
theorem canonicalBase32_decode_encode (bs : List Nat) (hbytes : ∀ b, b ∈ bs → b < 256) :
    canonicalBase32Decode (canonicalBase32Encode bs) = some bs :=
  canonicalBase32_decode_encode_aux bs.length bs (Nat.le_refl _) hbytes

theorem canonicalBase32_encode_decode_aux (n : Nat) :
    ∀ cs bs : List Nat, cs.length ≤ n →
      canonicalBase32Decode cs = some bs →
      canonicalBase32Encode bs = cs := by
  induction n with
  | zero =>
    intro cs bs hlen hdec
    cases cs with
    | nil =>
      dsimp [canonicalBase32Decode] at hdec
      cases hdec
      rfl
    | cons _ _ => dsimp [List.length] at hlen; omega
  | succ m ih =>
    intro cs
    match cs with
    | [] =>
      intro bs _ hdec
      dsimp [canonicalBase32Decode] at hdec
      cases hdec
      rfl
    | [_] | [_, _] | [_, _, _] | [_, _, _, _]
    | [_, _, _, _, _] | [_, _, _, _, _, _]
    | [_, _, _, _, _, _, _] =>
      intro _ _ hdec; dsimp [canonicalBase32Decode] at hdec; cases hdec
    | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest =>
      intro bs hlen hdec
      dsimp [canonicalBase32Decode] at hdec
      cases h0 : decodeBase32Byte x0 with
      | invalid => rw [h0] at hdec; cases hdec
      | padding => rw [h0] at hdec; cases hdec
      | valid v0 =>
        rw [h0] at hdec; dsimp at hdec
        have ⟨hv0, he0, _⟩ := decodeBase32Byte_valid_inv x0 v0 h0
        cases h1 : decodeBase32Byte x1 with
        | invalid => rw [h1] at hdec; cases hdec
        | padding => rw [h1] at hdec; cases hdec
        | valid v1 =>
          rw [h1] at hdec; dsimp at hdec
          have ⟨hv1, he1, _⟩ := decodeBase32Byte_valid_inv x1 v1 h1
          cases h2 : decodeBase32Byte x2 with
          | invalid => rw [h2] at hdec; cases hdec
          | padding =>
            rw [h2] at hdec; dsimp at hdec
            have hp2 := decodeBase32Byte_padding_eq x2 h2
            split at hdec
            · rename_i hc
              have ⟨h3, h4, h5, h6, h7, hrest, htrail⟩ := hc
              cases hdec
              rw [hp2, h3, h4, h5, h6, h7, hrest]
              dsimp [canonicalBase32Encode]
              have e0 : (v0 * 8 + v1 / 4) / 8 = v0 := by omega
              have e1 : ((v0 * 8 + v1 / 4) % 8) * 4 = v1 := by omega
              rw [e0, e1, he0, he1]
            · cases hdec
          | valid v2 =>
            rw [h2] at hdec; dsimp at hdec
            have ⟨hv2, he2, _⟩ := decodeBase32Byte_valid_inv x2 v2 h2
            cases h3 : decodeBase32Byte x3 with
            | invalid => rw [h3] at hdec; cases hdec
            | padding => rw [h3] at hdec; cases hdec
            | valid v3 =>
              rw [h3] at hdec; dsimp at hdec
              have ⟨hv3, he3, _⟩ := decodeBase32Byte_valid_inv x3 v3 h3
              cases h4 : decodeBase32Byte x4 with
              | invalid => rw [h4] at hdec; cases hdec
              | padding =>
                rw [h4] at hdec; dsimp at hdec
                have hp4 := decodeBase32Byte_padding_eq x4 h4
                split at hdec
                · rename_i hc
                  have ⟨h5, h6, h7, hrest, htrail⟩ := hc
                  cases hdec
                  rw [hp4, h5, h6, h7, hrest]
                  dsimp [canonicalBase32Encode]
                  have e0 : (v0 * 8 + v1 / 4) / 8 = v0 := by omega
                  have e1 : ((v0 * 8 + v1 / 4) % 8) * 4 + ((v1 % 4) * 64 + v2 * 2 + v3 / 16) / 64 = v1 := by omega
                  have e2 : (((v1 % 4) * 64 + v2 * 2 + v3 / 16) / 2) % 32 = v2 := by omega
                  have e3 : (((v1 % 4) * 64 + v2 * 2 + v3 / 16) % 2) * 16 = v3 := by omega
                  rw [e0, e1, e2, e3, he0, he1, he2, he3]
                · cases hdec
              | valid v4 =>
                rw [h4] at hdec; dsimp at hdec
                have ⟨hv4, he4, _⟩ := decodeBase32Byte_valid_inv x4 v4 h4
                cases h5 : decodeBase32Byte x5 with
                | invalid => rw [h5] at hdec; cases hdec
                | padding =>
                  rw [h5] at hdec; dsimp at hdec
                  have hp5 := decodeBase32Byte_padding_eq x5 h5
                  split at hdec
                  · rename_i hc
                    have ⟨h6, h7, hrest, htrail⟩ := hc
                    cases hdec
                    rw [hp5, h6, h7, hrest]
                    dsimp [canonicalBase32Encode]
                    have e0 : (v0 * 8 + v1 / 4) / 8 = v0 := by omega
                    have e1 : ((v0 * 8 + v1 / 4) % 8) * 4 + ((v1 % 4) * 64 + v2 * 2 + v3 / 16) / 64 = v1 := by omega
                    have e2 : (((v1 % 4) * 64 + v2 * 2 + v3 / 16) / 2) % 32 = v2 := by omega
                    have e3 : (((v1 % 4) * 64 + v2 * 2 + v3 / 16) % 2) * 16 + ((v3 % 16) * 16 + v4 / 2) / 16 = v3 := by omega
                    have e4 : (((v3 % 16) * 16 + v4 / 2) % 16) * 2 = v4 := by omega
                    rw [e0, e1, e2, e3, e4, he0, he1, he2, he3, he4]
                  · cases hdec
                | valid v5 =>
                  rw [h5] at hdec; dsimp at hdec
                  have ⟨hv5, he5, _⟩ := decodeBase32Byte_valid_inv x5 v5 h5
                  cases h6 : decodeBase32Byte x6 with
                  | invalid => rw [h6] at hdec; cases hdec
                  | padding => rw [h6] at hdec; cases hdec
                  | valid v6 =>
                    rw [h6] at hdec; dsimp at hdec
                    have ⟨hv6, he6, _⟩ := decodeBase32Byte_valid_inv x6 v6 h6
                    cases h7 : decodeBase32Byte x7 with
                    | invalid => rw [h7] at hdec; cases hdec
                    | padding =>
                      rw [h7] at hdec; dsimp at hdec
                      have hp7 := decodeBase32Byte_padding_eq x7 h7
                      split at hdec
                      · rename_i hc
                        have ⟨hrest, htrail⟩ := hc
                        cases hdec
                        rw [hp7, hrest]
                        dsimp [canonicalBase32Encode]
                        have e0 : (v0 * 8 + v1 / 4) / 8 = v0 := by omega
                        have e1 : ((v0 * 8 + v1 / 4) % 8) * 4 + ((v1 % 4) * 64 + v2 * 2 + v3 / 16) / 64 = v1 := by omega
                        have e2 : (((v1 % 4) * 64 + v2 * 2 + v3 / 16) / 2) % 32 = v2 := by omega
                        have e3 : (((v1 % 4) * 64 + v2 * 2 + v3 / 16) % 2) * 16 + ((v3 % 16) * 16 + v4 / 2) / 16 = v3 := by omega
                        have e4 : (((v3 % 16) * 16 + v4 / 2) % 16) * 2 + ((v4 % 2) * 128 + v5 * 4 + v6 / 8) / 128 = v4 := by omega
                        have e5 : (((v4 % 2) * 128 + v5 * 4 + v6 / 8) / 4) % 32 = v5 := by omega
                        have e6 : (((v4 % 2) * 128 + v5 * 4 + v6 / 8) % 4) * 8 = v6 := by omega
                        rw [e0, e1, e2, e3, e4, e5, e6, he0, he1, he2, he3, he4, he5, he6]
                      · cases hdec
                    | valid v7 =>
                      rw [h7] at hdec; dsimp at hdec
                      have ⟨hv7, he7, _⟩ := decodeBase32Byte_valid_inv x7 v7 h7
                      cases hrest : canonicalBase32Decode rest with
                      | none => rw [hrest] at hdec; cases hdec
                      | some tail =>
                        rw [hrest] at hdec
                        cases hdec
                        dsimp [List.length] at hlen
                        have hih := ih rest tail (by omega) hrest
                        dsimp [canonicalBase32Encode]
                        have e0 : (v0 * 8 + v1 / 4) / 8 = v0 := by omega
                        have e1 : ((v0 * 8 + v1 / 4) % 8) * 4 + ((v1 % 4) * 64 + v2 * 2 + v3 / 16) / 64 = v1 := by omega
                        have e2 : (((v1 % 4) * 64 + v2 * 2 + v3 / 16) / 2) % 32 = v2 := by omega
                        have e3 : (((v1 % 4) * 64 + v2 * 2 + v3 / 16) % 2) * 16 + ((v3 % 16) * 16 + v4 / 2) / 16 = v3 := by omega
                        have e4 : (((v3 % 16) * 16 + v4 / 2) % 16) * 2 + ((v4 % 2) * 128 + v5 * 4 + v6 / 8) / 128 = v4 := by omega
                        have e5 : (((v4 % 2) * 128 + v5 * 4 + v6 / 8) / 4) % 32 = v5 := by omega
                        have e6 : (((v4 % 2) * 128 + v5 * 4 + v6 / 8) % 4) * 8 + ((v6 % 8) * 32 + v7) / 32 = v6 := by omega
                        have e7 : ((v6 % 8) * 32 + v7) % 32 = v7 := by omega
                        rw [e0, e1, e2, e3, e4, e5, e6, e7, he0, he1, he2, he3, he4, he5, he6, he7, hih]

/-- **Canonical Base32 Reverse Round-Trip (`encode ∘ decode = id` on accepted inputs)**:
    Any accepted canonical Base32 string is the unique canonical encoding of its output bytes. -/
theorem canonicalBase32_encode_decode (cs bs : List Nat)
    (h : canonicalBase32Decode cs = some bs) :
    canonicalBase32Encode bs = cs :=
  canonicalBase32_encode_decode_aux cs.length cs bs (Nat.le_refl _) h

/-- **Canonical Base32 Strict Injectivity Theorem**:
    Distinct canonical RFC 4648 Base32 strings NEVER decode to the same byte sequence. -/
theorem canonicalBase32_injective (s1 s2 out : List Nat)
    (h1 : canonicalBase32Decode s1 = some out)
    (h2 : canonicalBase32Decode s2 = some out) :
    s1 = s2 := by
  have e1 := canonicalBase32_encode_decode s1 out h1
  have e2 := canonicalBase32_encode_decode s2 out h2
  rw [← e1, e2]

/-! ## 4. `Account.init?(url:)` Query-Item Fold Model & Parser Differentials -/

inductive UrlScheme where
  | otpauth
  | tofu2Migrate
  | http
  | https
  | other
  deriving DecidableEq, Repr

inductive UrlHost where
  | totp
  | hotp
  | other
  deriving DecidableEq, Repr

inductive AlgoParam where
  | sha1
  | sha256
  | sha512
  | sha256Lower
  | unknownAlgo
  deriving DecidableEq, Repr

inductive QueryKey where
  | secret
  | algorithm
  | digits
  | issuer
  | counter
  | period
  | unknown
  deriving DecidableEq, Repr

inductive QueryItem where
  | secret (raw : List Nat)
  | algorithm (val : AlgoParam)
  | digits (val : Option Int)
  | issuer (val : Nat)
  | counter (val : Option Int)
  | period (val : Option Int)
  | unknown
  deriving DecidableEq, Repr

def QueryItem.key : QueryItem → QueryKey
  | .secret _    => .secret
  | .algorithm _ => .algorithm
  | .digits _    => .digits
  | .issuer _    => .issuer
  | .counter _   => .counter
  | .period _    => .period
  | .unknown     => .unknown

structure OtpAuthUrl where
  scheme     : UrlScheme
  host       : UrlHost
  queryItems : List QueryItem
  deriving DecidableEq, Repr

structure ParsedUrlAccount where
  timeBased : Bool
  secret    : List Nat
  algorithm : Algorithm
  digits    : Int
  counter   : Int
  period    : Int
  issuer    : Option Nat
  deriving DecidableEq, Repr

/-- Exact model of Tofu's `Account.init?(url:)` query-item fold (`Account.swift:29-56`). -/
def tofuFoldQueryItems : ParsedUrlAccount → List QueryItem → Option ParsedUrlAccount
  | acc, [] => some acc
  | acc, item :: rest =>
      match item with
      | .secret raw =>
          match tofuBase32Decode raw with
          | some bytes => tofuFoldQueryItems { acc with secret := bytes } rest
          | none       => tofuFoldQueryItems acc rest
      | .algorithm val =>
          match val with
          | .sha256 => tofuFoldQueryItems { acc with algorithm := .sha256 } rest
          | .sha512 => tofuFoldQueryItems { acc with algorithm := .sha512 } rest
          | _       => tofuFoldQueryItems acc rest  -- BUG: `.sha1` hits `default: break`!
      | .digits val =>
          match val with
          | some d =>
              if d < 6 ∨ d > 9 then none
              else tofuFoldQueryItems { acc with digits := d } rest
          | none => tofuFoldQueryItems acc rest
      | .issuer iss =>
          tofuFoldQueryItems { acc with issuer := some iss } rest
      | .counter val =>
          match val with
          | some c => tofuFoldQueryItems { acc with counter := c } rest
          | none   => tofuFoldQueryItems acc rest
      | .period val =>
          match val with
          | some p =>
              if p < 1 then none
              else tofuFoldQueryItems { acc with period := p } rest
          | none => tofuFoldQueryItems acc rest
      | .unknown =>
          tofuFoldQueryItems acc rest

/-- Exact model of `Account.init?(url:)` (`Account.swift:16-58`):
    Notice `u.scheme` is NEVER inspected! -/
def tofuParseUrl (u : OtpAuthUrl) : Option ParsedUrlAccount :=
  match u.host with
  | .other => none
  | .totp =>
      if u.queryItems.isEmpty then none
      else
        let init : ParsedUrlAccount :=
          { timeBased := true, secret := [], algorithm := .sha1,
            digits := 6, counter := 0, period := 30, issuer := none }
        match tofuFoldQueryItems init u.queryItems with
        | none => none
        | some acc => if acc.secret.isEmpty then none else some acc
  | .hotp =>
      if u.queryItems.isEmpty then none
      else
        let init : ParsedUrlAccount :=
          { timeBased := false, secret := [], algorithm := .sha1,
            digits := 6, counter := 0, period := 30, issuer := none }
        match tofuFoldQueryItems init u.queryItems with
        | none => none
        | some acc => if acc.secret.isEmpty then none else some acc

/-! ### Refutation Theorems Against Tofu's `Account.init?(url:)` -/

/-- **Refutation 5 (Algorithm-Sticky Parser Differential)**:
    `[("secret", "MY======"), ("algorithm", "SHA256"), ("algorithm", "SHA1")]`
    leaves `algorithm = .sha256` because `case .some("SHA1")` is missing and falls into
    `default: break` (`Account.swift:36-41`), diverging from last-wins authenticators! -/
theorem refute_url_algorithm_sticky_differential :
    ∃ acct : ParsedUrlAccount,
      tofuParseUrl { scheme := .otpauth
                     host := .totp
                     queryItems := [.secret b32_MY_padded,
                                    .algorithm .sha256,
                                    .algorithm .sha1] } = some acct ∧
      acct.algorithm = .sha256 := by
  refine ⟨{ timeBased := true, secret := [102], algorithm := .sha256,
            digits := 6, counter := 0, period := 30, issuer := none },
          by decide, rfl⟩

/-- **Refutation 6 (Missing URL Scheme Check Accepts `http://totp/...` & `tofu2-migrate://totp/...`)**:
    `Account.init?(url:)` never validates `url.scheme == "otpauth"`, accepting both `http://totp/...`
    and Tofu's second registered URL scheme `tofu2-migrate://totp/...`. -/
theorem refute_url_accepts_http_scheme :
    (∃ acct : ParsedUrlAccount,
      tofuParseUrl { scheme := .http
                     host := .totp
                     queryItems := [.secret b32_MY_padded] } = some acct) ∧
    (∃ acct : ParsedUrlAccount,
      tofuParseUrl { scheme := .tofu2Migrate
                     host := .totp
                     queryItems := [.secret b32_MY_padded] } = some acct) := by
  refine ⟨⟨{ timeBased := true, secret := [102], algorithm := .sha1,
             digits := 6, counter := 0, period := 30, issuer := none }, by decide⟩,
          ⟨{ timeBased := true, secret := [102], algorithm := .sha1,
             digits := 6, counter := 0, period := 30, issuer := none }, by decide⟩⟩

/-- **Refutation 7 (Silent Lowercase & Unknown Algorithm Downgrade to SHA1)**:
    `algorithm=sha256` (lowercase) and `algorithm=MD5` (unknown) both hit `default: break`
    and silently accept the account with `algorithm = .sha1`. -/
theorem refute_url_silent_algorithm_downgrade :
    (∃ acct : ParsedUrlAccount,
      tofuParseUrl { scheme := .otpauth, host := .totp,
                     queryItems := [.secret b32_MY_padded, .algorithm .sha256Lower] } = some acct ∧
      acct.algorithm = .sha1) ∧
    (∃ acct : ParsedUrlAccount,
      tofuParseUrl { scheme := .otpauth, host := .totp,
                     queryItems := [.secret b32_MY_padded, .algorithm .unknownAlgo] } = some acct ∧
      acct.algorithm = .sha1) := by
  refine ⟨⟨{ timeBased := true, secret := [102], algorithm := .sha1,
             digits := 6, counter := 0, period := 30, issuer := none }, by decide, rfl⟩,
          ⟨{ timeBased := true, secret := [102], algorithm := .sha1,
             digits := 6, counter := 0, period := 30, issuer := none }, by decide, rfl⟩⟩

/-- **Refutation 8 (Missing HOTP Counter Silently Defaults to 0 & Invalid Trailing Secret Ignored)**:
    An `otpauth://hotp/...` URI without `counter` silently succeeds with `counter = 0`,
    and an invalid trailing `secret=1` is silently ignored instead of rejecting the URI. -/
theorem refute_url_hotp_missing_counter_and_invalid_secret_ignored :
    (∃ acct : ParsedUrlAccount,
      tofuParseUrl { scheme := .otpauth, host := .hotp,
                     queryItems := [.secret b32_MY_padded] } = some acct ∧
      acct.counter = 0) ∧
    (∃ acct : ParsedUrlAccount,
      tofuParseUrl { scheme := .otpauth, host := .totp,
                     queryItems := [.secret b32_MY_padded, .secret [49]] } = some acct ∧
      acct.secret = [102]) := by
  refine ⟨⟨{ timeBased := false, secret := [102], algorithm := .sha1,
             digits := 6, counter := 0, period := 30, issuer := none }, by decide, rfl⟩,
          ⟨{ timeBased := true, secret := [102], algorithm := .sha1,
             digits := 6, counter := 0, period := 30, issuer := none }, by decide, rfl⟩⟩

/-! ## 5. Hardened Strict `otpauth://` Parser & Safety Theorems -/

def keyInList (k : QueryKey) : List QueryKey → Bool
  | [] => false
  | k' :: ks => (k == k') || keyInList k ks

def hasDuplicateKeyAux (seen : List QueryKey) : List QueryItem → Bool
  | [] => false
  | item :: rest =>
      let k := item.key
      if keyInList k seen then true
      else hasDuplicateKeyAux (k :: seen) rest

def hasDuplicateKey (items : List QueryItem) : Bool :=
  hasDuplicateKeyAux [] items

structure HardenedFoldState where
  account    : ParsedUrlAccount
  hasCounter : Bool
  deriving DecidableEq, Repr

def hardenedFoldQueryItems : HardenedFoldState → List QueryItem → Option HardenedFoldState
  | st, [] => some st
  | st, item :: rest =>
      match item with
      | .secret raw =>
          match canonicalBase32Decode raw with
          | some bytes =>
              match bytes.isEmpty with
              | true => none
              | false => hardenedFoldQueryItems { st with account := { st.account with secret := bytes } } rest
          | none => none
      | .algorithm val =>
          match val with
          | .sha1   => hardenedFoldQueryItems { st with account := { st.account with algorithm := .sha1 } } rest
          | .sha256 => hardenedFoldQueryItems { st with account := { st.account with algorithm := .sha256 } } rest
          | .sha512 => hardenedFoldQueryItems { st with account := { st.account with algorithm := .sha512 } } rest
          | _       => none
      | .digits val =>
          match val with
          | some d =>
              if 6 ≤ d ∧ d ≤ 9 then
                hardenedFoldQueryItems { st with account := { st.account with digits := d } } rest
              else none
          | none => none
      | .issuer iss =>
          hardenedFoldQueryItems { st with account := { st.account with issuer := some iss } } rest
      | .counter val =>
          match val with
          | some c =>
              if 0 ≤ c ∧ c ≤ (UINT64_MAX : Int) then
                hardenedFoldQueryItems
                  { account := { st.account with counter := c }, hasCounter := true } rest
              else none
          | none => none
      | .period val =>
          match val with
          | some p =>
              if 1 ≤ p ∧ p ≤ (UINT32_MAX : Int) then
                hardenedFoldQueryItems { st with account := { st.account with period := p } } rest
              else none
          | none => none
      | .unknown => none

def hardenedInitTotp : HardenedFoldState :=
  { account := { timeBased := true, secret := [], algorithm := .sha1,
                 digits := 6, counter := 0, period := 30, issuer := none }
    hasCounter := false }

def hardenedInitHotp : HardenedFoldState :=
  { account := { timeBased := false, secret := [], algorithm := .sha1,
                 digits := 6, counter := 0, period := 30, issuer := none }
    hasCounter := false }

def hardenedParseUrl (u : OtpAuthUrl) : Option ParsedUrlAccount :=
  match u.scheme with
  | .otpauth =>
      match hasDuplicateKey u.queryItems with
      | true => none
      | false =>
        match u.host with
        | .other => none
        | .totp =>
            match hardenedFoldQueryItems hardenedInitTotp u.queryItems with
            | none => none
            | some st =>
                match st.account.secret.isEmpty with
                | true => none
                | false => some st.account
        | .hotp =>
            match hardenedFoldQueryItems hardenedInitHotp u.queryItems with
            | none => none
            | some st =>
                match st.account.secret.isEmpty, st.hasCounter with
                | false, true => some st.account
                | _, _ => none
  | _ => none

/-- **Hardened URL Theorem 1**: Rejects every URI whose scheme is not `otpauth`. -/
theorem hardened_rejects_non_otpauth (u : OtpAuthUrl) (h : u.scheme ≠ .otpauth) :
    hardenedParseUrl u = none := by
  dsimp [hardenedParseUrl]
  cases hs : u.scheme with
  | otpauth => exact False.elim (h hs)
  | tofu2Migrate | http | https | other => rfl

/-- **Hardened URL Theorem 2**: Rejects every URI containing duplicate query keys. -/
theorem hardened_rejects_duplicate_keys (u : OtpAuthUrl) (h : hasDuplicateKey u.queryItems = true) :
    hardenedParseUrl u = none := by
  dsimp [hardenedParseUrl]
  cases u.scheme with
  | otpauth =>
    dsimp
    rw [h]
  | tofu2Migrate | http | https | other => rfl

theorem hardenedFold_rejects_unknown_algo (items : List QueryItem) :
    ∀ st : HardenedFoldState,
      (.algorithm .unknownAlgo) ∈ items →
      hardenedFoldQueryItems st items = none := by
  induction items with
  | nil =>
    intro _ hmem
    cases hmem
  | cons item rest ih =>
    intro st hmem
    simp only [List.mem_cons] at hmem
    cases hmem with
    | inl heq =>
      subst heq
      rfl
    | inr htail =>
      cases item with
      | secret raw =>
        dsimp [hardenedFoldQueryItems]
        cases canonicalBase32Decode raw with
        | none => rfl
        | some bytes =>
          dsimp
          cases bytes.isEmpty with
          | true => rfl
          | false => exact ih _ htail
      | algorithm val =>
        dsimp [hardenedFoldQueryItems]
        cases val with
        | sha1 | sha256 | sha512 => exact ih _ htail
        | sha256Lower | unknownAlgo => rfl
      | digits val =>
        dsimp [hardenedFoldQueryItems]
        cases val with
        | none => rfl
        | some d =>
          dsimp
          split
          · exact ih _ htail
          · rfl
      | issuer _ =>
        dsimp [hardenedFoldQueryItems]
        exact ih _ htail
      | counter val =>
        dsimp [hardenedFoldQueryItems]
        cases val with
        | none => rfl
        | some c =>
          dsimp
          split
          · exact ih _ htail
          · rfl
      | period val =>
        dsimp [hardenedFoldQueryItems]
        cases val with
        | none => rfl
        | some p =>
          dsimp
          split
          · exact ih _ htail
          · rfl
      | unknown => rfl

/-- **Hardened URL Theorem 3**: Rejects every URI containing an unknown algorithm. -/
theorem hardened_rejects_unknown_algorithm (u : OtpAuthUrl)
    (h : (.algorithm .unknownAlgo) ∈ u.queryItems) :
    hardenedParseUrl u = none := by
  dsimp [hardenedParseUrl]
  cases u.scheme with
  | tofu2Migrate | http | https | other => rfl
  | otpauth =>
    dsimp
    cases hasDuplicateKey u.queryItems with
    | true => rfl
    | false =>
      dsimp
      cases u.host with
      | other => rfl
      | totp | hotp =>
        dsimp
        rw [hardenedFold_rejects_unknown_algo u.queryItems _ h]

/-- **Hardened URL Theorem 4**: Concrete rejection of sticky duplicate algorithm pair,
    `http://` scheme, lowercase algorithm, and missing HOTP counter. -/
theorem hardened_rejects_all_differential_witnesses :
    hardenedParseUrl { scheme := .otpauth, host := .totp,
                       queryItems := [.secret b32_MY_padded,
                                      .algorithm .sha256, .algorithm .sha1] } = none ∧
    hardenedParseUrl { scheme := .http, host := .totp,
                       queryItems := [.secret b32_MY_padded] } = none ∧
    hardenedParseUrl { scheme := .otpauth, host := .totp,
                       queryItems := [.secret b32_MY_padded, .algorithm .sha256Lower] } = none ∧
    hardenedParseUrl { scheme := .otpauth, host := .hotp,
                       queryItems := [.secret b32_MY_padded] } = none := by
  decide

abbrev validParsedBounds (a : ParsedUrlAccount) : Prop :=
  6 ≤ a.digits ∧ a.digits ≤ 9 ∧
  1 ≤ a.period ∧ a.period ≤ (UINT32_MAX : Int) ∧
  0 ≤ a.counter ∧ a.counter ≤ (UINT64_MAX : Int)

theorem hardenedFold_preserves_bounds (items : List QueryItem) :
    ∀ st st' : HardenedFoldState,
      validParsedBounds st.account →
      hardenedFoldQueryItems st items = some st' →
      validParsedBounds st'.account := by
  induction items with
  | nil =>
    intro st st' hinv hres
    dsimp [hardenedFoldQueryItems] at hres
    cases hres
    exact hinv
  | cons item rest ih =>
    intro st st' hinv hres
    cases item with
    | secret raw =>
      dsimp [hardenedFoldQueryItems] at hres
      cases hdec : canonicalBase32Decode raw with
      | none => rw [hdec] at hres; cases hres
      | some bytes =>
        rw [hdec] at hres; dsimp at hres
        cases he : bytes.isEmpty with
        | true => rw [he] at hres; cases hres
        | false =>
          rw [he] at hres; dsimp at hres
          exact ih { st with account := { st.account with secret := bytes } } st' hinv hres
    | algorithm val =>
      dsimp [hardenedFoldQueryItems] at hres
      cases val with
      | sha1 =>
        dsimp at hres
        exact ih { st with account := { st.account with algorithm := .sha1 } } st' hinv hres
      | sha256 =>
        dsimp at hres
        exact ih { st with account := { st.account with algorithm := .sha256 } } st' hinv hres
      | sha512 =>
        dsimp at hres
        exact ih { st with account := { st.account with algorithm := .sha512 } } st' hinv hres
      | sha256Lower | unknownAlgo => cases hres
    | digits val =>
      dsimp [hardenedFoldQueryItems] at hres
      cases val with
      | none => cases hres
      | some d =>
        dsimp at hres
        split at hres
        · rename_i hd
          exact ih { st with account := { st.account with digits := d } } st'
            ⟨hd.1, hd.2, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2⟩ hres
        · cases hres
    | issuer iss =>
      dsimp [hardenedFoldQueryItems] at hres
      exact ih { st with account := { st.account with issuer := some iss } } st' hinv hres
    | counter val =>
      dsimp [hardenedFoldQueryItems] at hres
      cases val with
      | none => cases hres
      | some c =>
        dsimp at hres
        split at hres
        · rename_i hc
          exact ih { account := { st.account with counter := c }, hasCounter := true } st'
            ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hc.1, hc.2⟩ hres
        · cases hres
    | period val =>
      dsimp [hardenedFoldQueryItems] at hres
      cases val with
      | none => cases hres
      | some p =>
        dsimp at hres
        split at hres
        · rename_i hp
          exact ih { st with account := { st.account with period := p } } st'
            ⟨hinv.1, hinv.2.1, hp.1, hp.2, hinv.2.2.2.2.1, hinv.2.2.2.2.2⟩ hres
        · cases hres
    | unknown =>
      dsimp [hardenedFoldQueryItems] at hres
      cases hres

/-- **Hardened URL Theorem 5 (Post-Parse Security Invariant)**:
    Every account accepted by `hardenedParseUrl` comes from an `otpauth://` URI with
    no duplicate keys, non-empty secret, `digits ∈ [6, 9]`, `period ∈ [1, UINT32_MAX]`,
    and `counter ∈ [0, UINT64_MAX]`. -/
theorem hardened_accepts_implies_valid_invariants (u : OtpAuthUrl) (acct : ParsedUrlAccount)
    (h : hardenedParseUrl u = some acct) :
    u.scheme = .otpauth ∧
    hasDuplicateKey u.queryItems = false ∧
    validParsedBounds acct ∧
    0 < acct.secret.length := by
  dsimp [hardenedParseUrl] at h
  cases hs : u.scheme with
  | tofu2Migrate | http | https | other => rw [hs] at h; cases h
  | otpauth =>
    rw [hs] at h; dsimp at h
    cases hd : hasDuplicateKey u.queryItems with
    | true => rw [hd] at h; cases h
    | false =>
      rw [hd] at h; dsimp at h
      have hInitBounds : validParsedBounds hardenedInitTotp.account := by decide
      have hInitBoundsH : validParsedBounds hardenedInitHotp.account := by decide
      cases hh : u.host with
      | other => rw [hh] at h; cases h
      | totp =>
        rw [hh] at h; dsimp at h
        cases hf : hardenedFoldQueryItems hardenedInitTotp u.queryItems with
        | none => rw [hf] at h; cases h
        | some st =>
          rw [hf] at h; dsimp at h
          cases he : st.account.secret.isEmpty with
          | true => rw [he] at h; cases h
          | false =>
            rw [he] at h; dsimp at h
            cases h
            refine ⟨rfl, rfl, hardenedFold_preserves_bounds u.queryItems hardenedInitTotp st hInitBounds hf, ?_⟩
            cases hsec : st.account.secret with
            | nil => rw [hsec] at he; cases he
            | cons _ _ => dsimp [List.length]; omega
      | hotp =>
        rw [hh] at h; dsimp at h
        cases hf : hardenedFoldQueryItems hardenedInitHotp u.queryItems with
        | none => rw [hf] at h; cases h
        | some st =>
          rw [hf] at h; dsimp at h
          cases he : st.account.secret.isEmpty with
          | true => rw [he] at h; cases h
          | false =>
            rw [he] at h
            cases hc : st.hasCounter with
            | false => rw [hc] at h; cases h
            | true =>
              rw [hc] at h; dsimp at h
              cases h
              refine ⟨rfl, rfl, hardenedFold_preserves_bounds u.queryItems hardenedInitHotp st hInitBoundsH hf, ?_⟩
              cases hsec : st.account.secret with
              | nil => rw [hsec] at he; cases he
              | cons _ _ => dsimp [List.length]; omega

end TofuVerify.Base32AndUrl
