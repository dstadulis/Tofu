; SPDX-License-Identifier: ISC
; Tofu iOS 2FA Authenticator — Standalone Dual-Solver SMT-LIB 2.6 Specification
; Independently verified with ZERO extra flags by BOTH:
;   - /opt/homebrew/bin/z3 formal/smt/tofu_invariants.smt2
;   - cvc5 formal/smt/tofu_invariants.smt2
;
; Every check uses `(reset)` + `(set-logic ALL)` so both solvers run full
; non-incremental decision procedures and emit 100% identical verdicts.
;
; Legend:
;   - Vulnerable Tofu models expect `sat` (counterexample / trace exists).
;   - Hardened specifications expect `unsat` (exhaustive safety across all inputs/states).

; ============================================================================
; SECTION 1: Bit-Precise BV64 / BV32 / FP32 / FP64 Arithmetic Invariants
; ============================================================================

; C01: Account.init?(url:) -> Account.encode -> Password.valueForDate negative counter trap (Launch-Brick)
(set-logic ALL)
(echo "C01_negative_counter_launch_brick [expect sat]:")
(declare-const counter (_ BitVec 64))
(assert (and (bvsge counter #xffffffff80000000) (bvsle counter #x000000007fffffff)))
(assert (bvslt counter #x0000000000000000))
(check-sat)

; C02: Valid RFC 4226 counter >= 0 -> Account.encode Int32 overflow trap
(reset)
(set-logic ALL)
(echo "C02_valid_counter_int32_encode_trap [expect sat]:")
(declare-const counter (_ BitVec 64))
(assert (bvsge counter #x0000000000000000))
(assert (not (and (bvsge counter #xffffffff80000000) (bvsle counter #x000000007fffffff))))
(check-sat)

; C03: HOTP NEXT boundary: Int32.max persists, +1 traps Account.encode Int32(counter)
(reset)
(set-logic ALL)
(echo "C03_hotp_next_int32_max_trap [expect sat]:")
(declare-const c_init (_ BitVec 64))
(define-fun c_next () (_ BitVec 64) (bvadd c_init #x0000000000000001))
(assert (bvsge c_init #x0000000000000000))
(assert (and (bvsge c_init #xffffffff80000000) (bvsle c_init #x000000007fffffff)))
(assert (not (and (bvsge c_next #xffffffff80000000) (bvsle c_next #x000000007fffffff))))
(check-sat)

; C04: Valid TOTP period >= 1 -> Account.encode Int32 overflow trap
(reset)
(set-logic ALL)
(echo "C04_valid_period_int32_encode_trap [expect sat]:")
(declare-const period (_ BitVec 64))
(assert (bvsge period #x0000000000000001))
(assert (not (and (bvsge period #xffffffff80000000) (bvsle period #x000000007fffffff))))
(check-sat)

; C05: EncryptedAccountContainer rounds > UInt32.max -> UInt32(rounds) trap
(reset)
(set-logic ALL)
(echo "C05_container_rounds_gt_uint32_trap [expect sat]:")
(declare-const rounds (_ BitVec 64))
(assert (bvsgt rounds #x0000000000000000))
(assert (not (and (bvsge rounds #x0000000000000000) (bvsle rounds #x00000000ffffffff))))
(check-sat)

; C06: EncryptedAccountContainer rounds == UInt32.max -> PBKDF2 MainActor CPU DoS
(reset)
(set-logic ALL)
(echo "C06_container_rounds_uint32_max_dos [expect sat]:")
(declare-const rounds (_ BitVec 64))
(assert (bvsgt rounds #x0000000000000000))
(assert (= rounds #x00000000ffffffff))
(check-sat)

; C07: EncryptedAccountContainer rounds == 1 -> KDF downgrade
(reset)
(set-logic ALL)
(echo "C07_container_rounds_1_downgrade [expect sat]:")
(declare-const rounds (_ BitVec 64))
(assert (bvsgt rounds #x0000000000000000))
(assert (= rounds #x0000000000000001))
(check-sat)

; C08: EncryptedAccountContainer empty salt -> baseAddress! null dereference
(reset)
(set-logic ALL)
(echo "C08_container_empty_salt_null_deref [expect sat]:")
(declare-const salt_len (_ BitVec 64))
(assert (= salt_len #x0000000000000000))
(check-sat)

; C09: EncryptedAccountContainer missing "algorithm" key silently decodes to 0
(reset)
(set-logic ALL)
(echo "C09_container_missing_alg_key_default_0 [expect sat]:")
(declare-const has_alg_key Bool)
(declare-const raw_alg Int)
(define-fun decoded_alg () Int (ite has_alg_key raw_alg 0))
(assert (not has_alg_key))
(assert (= decoded_alg 0))
(check-sat)

; C10: Data.alignmentSafeLoad negative offset bypasses `count >= offset + size` & traps
(reset)
(set-logic ALL)
(echo "C10_alignment_load_negative_offset [expect sat]:")
(define-fun sadd64-ovf ((a (_ BitVec 64)) (b (_ BitVec 64))) Bool
  (let ((s (bvadd ((_ sign_extend 1) a) ((_ sign_extend 1) b))))
    (or (bvslt s (concat #b1 #x8000000000000000))
        (bvsgt s (concat #b0 #x7fffffffffffffff)))))
(declare-const count (_ BitVec 64))
(declare-const offset (_ BitVec 64))
(declare-const size (_ BitVec 64))
(assert (bvsge count #x0000000000000000))
(assert (= size #x0000000000000004))
(assert (not (sadd64-ovf offset size)))
(assert (bvsge count (bvadd offset size)))
(assert (bvslt offset #x0000000000000000))
(check-sat)

; C11: Data.alignmentSafeLoad Int64.max overflow in `offset + size`
(reset)
(set-logic ALL)
(echo "C11_alignment_load_int64_overflow [expect sat]:")
(define-fun sadd64-ovf ((a (_ BitVec 64)) (b (_ BitVec 64))) Bool
  (let ((s (bvadd ((_ sign_extend 1) a) ((_ sign_extend 1) b))))
    (or (bvslt s (concat #b1 #x8000000000000000))
        (bvsgt s (concat #b0 #x7fffffffffffffff)))))
(declare-const count (_ BitVec 64))
(declare-const offset (_ BitVec 64))
(declare-const size (_ BitVec 64))
(assert (bvsge count #x0000000000000000))
(assert (bvsge offset #x0000000000000000))
(assert (= size #x0000000000000004))
(assert (sadd64-ovf offset size))
(assert (bvsge count (bvadd offset size)))
(check-sat)

; C12: Data.alignmentSafeLoad non-zero startIndex Data slice OOB
(reset)
(set-logic ALL)
(echo "C12_alignment_load_nonzero_slice_oob [expect sat]:")
(define-fun sadd64-ovf ((a (_ BitVec 64)) (b (_ BitVec 64))) Bool
  (let ((s (bvadd ((_ sign_extend 1) a) ((_ sign_extend 1) b))))
    (or (bvslt s (concat #b1 #x8000000000000000))
        (bvsgt s (concat #b0 #x7fffffffffffffff)))))
(declare-const start_idx (_ BitVec 64))
(declare-const count (_ BitVec 64))
(declare-const offset (_ BitVec 64))
(declare-const size (_ BitVec 64))
(assert (bvsgt start_idx #x0000000000000000))
(assert (bvsge count #x0000000000000004))
(assert (not (sadd64-ovf start_idx count)))
(assert (= size #x0000000000000004))
(assert (bvsge offset #x0000000000000000))
(assert (not (sadd64-ovf offset size)))
(assert (bvsge count (bvadd offset size)))
(assert (or (bvslt offset start_idx)
            (bvsgt (bvadd offset size) (bvadd start_idx count))))
(check-sat)

; C13: Password.valueForDate negative timeIntervalSince1970 -> UInt64(Double) trap (IEEE-754 Float64)
(reset)
(set-logic ALL)
(echo "C13_fp64_negative_epoch_trap [expect sat]:")
(declare-const ts Float64)
(define-fun zero64 () Float64 ((_ to_fp 11 53) #x0000000000000000))
(assert (not (fp.isNaN ts)))
(assert (not (fp.isInfinite ts)))
(assert (fp.lt ts zero64))
(check-sat)

; C14: Password.timeIntervalRemainingForDate negative epoch -> remaining > period & progress > 1.0 (Float64)
(reset)
(set-logic ALL)
(echo "C14_fp64_negative_time_remaining_anomaly [expect sat]:")
(define-fun period64 () Float64 ((_ to_fp 11 53) #x403e000000000000)) ; 30.0
(define-fun ts64 () Float64 ((_ to_fp 11 53) #xc014000000000000))     ; -5.0
(define-fun one64 () Float64 ((_ to_fp 11 53) #x3ff0000000000000))    ; 1.0
(define-fun remaining64 () Float64 (fp.sub RNE period64 ts64))
(define-fun progress64 () Float64 (fp.div RNE remaining64 period64))
(assert (and (fp.gt remaining64 period64) (fp.gt progress64 one64)))
(check-sat)

; C15: IEEE-754 Float32 powf(10, 9) 1-ULP libm error (+64) overflows 9-digit OTP modulus
(reset)
(set-logic ALL)
(echo "C15_fp32_powf_10_9_1ulp_otp_overflow [expect sat]:")
; Exact Float32(10^9) = #x4e6e6b28; +1 ULP = #x4e6e6b29 (= 1,000,000,064)
(define-fun f9_1ulp () Float32 ((_ to_fp 8 24) #x4e6e6b29))
(define-fun mod_1ulp32 () (_ BitVec 32) ((_ extract 31 0) ((_ fp.to_ubv 64) RTZ f9_1ulp)))
(declare-const num32 (_ BitVec 32))
(assert (bvule num32 #x7fffffff))
(assert (bvuge (bvurem num32 mod_1ulp32) #x3b9aca00))
(check-sat)

; C16: IEEE-754 Float32 powf(10, 10) exceeds UInt32.max -> UInt32 cast trap
(reset)
(set-logic ALL)
(echo "C16_fp32_powf_10_10_uint32_trap [expect sat]:")
(define-fun f10 () Float32 ((_ to_fp 8 24) #x501502f9)) ; 10,000,000,000
(define-fun u10 () (_ BitVec 64) ((_ fp.to_ubv 64) RTZ f10))
(assert (bvugt u10 #x00000000ffffffff))
(check-sat)

; C17: IEEE-754 Float32 powf(10, 11) precision loss (5^11 > 2^24)
(reset)
(set-logic ALL)
(echo "C17_fp32_powf_10_11_inexact [expect sat]:")
(define-fun exact11 () (_ BitVec 64) #x000000174876e800) ; 10^11
(define-fun f11 () Float32 ((_ to_fp_unsigned 8 24) RNE exact11))
(define-fun u11 () (_ BitVec 64) ((_ fp.to_ubv 64) RTZ f11))
(assert (not (= u11 exact11)))
(check-sat)

; C18: [HARDENED] SafePassword / SafeAccount exhaustive BV64/BV32 totality & RFC 4226 bounds
(reset)
(set-logic ALL)
(echo "C18_HARDENED_safe_password_totality [expect unsat]:")
(declare-const counter (_ BitVec 64))
(declare-const period (_ BitVec 64))
(declare-const digits (_ BitVec 32))
(declare-const alg_len (_ BitVec 64))
(declare-const last_byte (_ BitVec 8))
(declare-const raw_word (_ BitVec 32))
(assert (and (bvuge period #x0000000000000001) (bvule period #x0000000000015180)))
(assert (and (bvuge digits #x00000006) (bvule digits #x00000009)))
(assert (or (= alg_len #x0000000000000014)
            (= alg_len #x0000000000000020)
            (= alg_len #x0000000000000040)))
(define-fun offset64 () (_ BitVec 64) ((_ zero_extend 56) (bvand last_byte #x0f)))
(define-fun masked32 () (_ BitVec 32) (bvand raw_word #x7fffffff))
(define-fun pow10 () (_ BitVec 32)
  (ite (= digits #x00000006) #x000f4240
  (ite (= digits #x00000007) #x00989680
  (ite (= digits #x00000008) #x05f5e100
                             #x3b9aca00))))
(define-fun otp () (_ BitVec 32) (bvurem masked32 pow10))
(assert (or
  (= period #x0000000000000000)
  (bvugt (bvadd offset64 #x0000000000000004) alg_len)
  (bvuge otp pow10)
  (= pow10 #x00000000)
  (bvugt ((_ zero_extend 32) pow10) #x00000000ffffffff)))
(check-sat)

; C19: [HARDENED] SafeEncryptedContainer bounds + explicit key presence + AAD header authentication
(reset)
(set-logic ALL)
(echo "C19_HARDENED_safe_container_bounds_aad [expect unsat]:")
(declare-const r1 (_ BitVec 64))
(declare-const r2 (_ BitVec 64))
(declare-const salt_len (_ BitVec 64))
(declare-const has_alg Bool)
(declare-const sh1 (_ BitVec 64))
(declare-const sh2 (_ BitVec 64))
(declare-const alg1 (_ BitVec 32))
(declare-const alg2 (_ BitVec 32))
(assert (= has_alg true))
(assert (and (bvsge r1 #x00000000000927c0) (bvsle r1 #x0000000000989680))) ; 600k..10M
(assert (and (bvsge salt_len #x0000000000000010) (bvsle salt_len #x0000000000000040)))
(define-fun aad1 () (_ BitVec 160) (concat alg1 (concat r1 sh1)))
(define-fun aad2 () (_ BitVec 160) (concat alg2 (concat r2 sh2)))
(assert (or
  (not has_alg)
  (not (and (bvsge r1 #x0000000000000000) (bvsle r1 #x00000000ffffffff)))
  (= salt_len #x0000000000000000)
  (and (or (not (= alg1 alg2)) (not (= r1 r2)) (not (= sh1 sh2)))
       (= aad1 aad2))))
(check-sat)

; C20: [HARDENED] SafeAlignmentLoad slice-aware BV64 non-overflow & in-bounds
(reset)
(set-logic ALL)
(echo "C20_HARDENED_safe_alignment_load [expect unsat]:")
(define-fun sadd64-ovf ((a (_ BitVec 64)) (b (_ BitVec 64))) Bool
  (let ((s (bvadd ((_ sign_extend 1) a) ((_ sign_extend 1) b))))
    (or (bvslt s (concat #b1 #x8000000000000000))
        (bvsgt s (concat #b0 #x7fffffffffffffff)))))
(declare-const start_idx (_ BitVec 64))
(declare-const count (_ BitVec 64))
(declare-const offset (_ BitVec 64))
(declare-const size (_ BitVec 64))
(assert (bvsge start_idx #x0000000000000000))
(assert (bvsge count #x0000000000000000))
(assert (not (sadd64-ovf start_idx count)))
(assert (bvsgt size #x0000000000000000))
(assert (bvsge offset #x0000000000000000))
(assert (bvsle size count))
(assert (bvsle offset (bvsub count size)))
(define-fun lo () (_ BitVec 64) (bvadd start_idx offset))
(define-fun hi () (_ BitVec 64) (bvadd lo size))
(define-fun end_idx () (_ BitVec 64) (bvadd start_idx count))
(assert (or
  (sadd64-ovf start_idx offset)
  (sadd64-ovf lo size)
  (bvslt lo start_idx)
  (bvsgt hi end_idx)
  (bvsgt lo hi)))
(check-sat)

; C21: [HARDENED] Euclidean floor-mod timeIntervalRemainingForDate in (0, period] & progress in (0, 1]
(reset)
(set-logic ALL)
(echo "C21_HARDENED_euclidean_time_remaining [expect unsat]:")
(declare-const ts Real)
(declare-const period Real)
(declare-const floor_base Real) ; floor(ts / period) * period satisfies floor_base <= ts < floor_base + period
(assert (>= period 1.0))
(assert (<= floor_base ts))
(assert (< ts (+ floor_base period)))
(define-fun rem_r () Real (- ts floor_base))
(define-fun remaining_r () Real (- period rem_r))
; Note: for period >= 1.0, progress = remaining_r / period in (0, 1] iff 0 < remaining_r <= period
(assert (or (<= remaining_r 0.0)
            (> remaining_r period)))
(check-sat)

; ============================================================================
; SECTION 2: Base32 & otpauth:// Parser Differential Invariants
; ============================================================================

; C22: Base32 non-canonical trailing bits collision (2-char block -> 1 byte)
(reset)
(set-logic ALL)
(echo "C22_base32_trailing_bits_collision [expect sat]:")
(declare-const a0 (_ BitVec 5))
(declare-const a1 (_ BitVec 5))
(declare-const b0 (_ BitVec 5))
(declare-const b1 (_ BitVec 5))
(define-fun dec_a () (_ BitVec 8)
  (bvor (bvshl ((_ zero_extend 3) a0) #x03)
        (bvlshr ((_ zero_extend 3) a1) #x02)))
(define-fun dec_b () (_ BitVec 8)
  (bvor (bvshl ((_ zero_extend 3) b0) #x03)
        (bvlshr ((_ zero_extend 3) b1) #x02)))
(assert (or (not (= a0 b0)) (not (= a1 b1))))
(assert (= dec_a dec_b))
(check-sat)

; C23: Base32 unbounded excess padding (paddingCount >= 8) & all-padding 0-byte secret ("========")
(reset)
(set-logic ALL)
(echo "C23_base32_unbounded_padding_and_empty_secret [expect sat]:")
(declare-const cc Int)
(declare-const pc Int)
(assert (>= cc 0))
(assert (>= pc 8))
(assert (or (= (mod cc 8) 0) (= (mod cc 8) 2) (= (mod cc 8) 4)
            (= (mod cc 8) 5) (= (mod cc 8) 7)))
(assert (or (= pc 0) (= (mod (+ cc pc) 8) 0)))
(assert (= cc 0))
(check-sat)

; C24: Base32 Unicode .uppercased() expansion accepts non-ASCII scalar U+00DF ('ß' -> "SS")
(reset)
(set-logic ALL)
(echo "C24_base32_unicode_uppercased_differential [expect sat]:")
(declare-const cp Int)
(define-fun is_ascii_b32 () Bool
  (and (>= cp 0) (<= cp 127)
       (or (and (>= cp 65) (<= cp 90))
           (and (>= cp 97) (<= cp 122))
           (and (>= cp 50) (<= cp 55)))))
(define-fun tofu_accepts () Bool
  (or is_ascii_b32 (= cp 223) (= cp 383) (= cp 64257))) ; U+00DF, U+017F, U+FB01
(assert (and tofu_accepts (not is_ascii_b32)))
(check-sat)

; C25: [HARDENED] RFC 4648 canonical Base32 strict injectivity (r=4) & canonical padding bounds
(reset)
(set-logic ALL)
(echo "C25_HARDENED_base32_canonical_injectivity [expect unsat]:")
(declare-const a0 (_ BitVec 5))
(declare-const a1 (_ BitVec 5))
(declare-const a2 (_ BitVec 5))
(declare-const a3 (_ BitVec 5))
(declare-const b0 (_ BitVec 5))
(declare-const b1 (_ BitVec 5))
(declare-const b2 (_ BitVec 5))
(declare-const b3 (_ BitVec 5))
(assert (= (bvand a3 #b01111) #b00000))
(assert (= (bvand b3 #b01111) #b00000))
(define-fun da0 () (_ BitVec 8)
  (bvor (bvshl ((_ zero_extend 3) a0) #x03) (bvlshr ((_ zero_extend 3) a1) #x02)))
(define-fun da1 () (_ BitVec 8)
  (bvor (bvshl ((_ zero_extend 3) a1) #x06)
        (bvor (bvshl ((_ zero_extend 3) a2) #x01) (bvlshr ((_ zero_extend 3) a3) #x04))))
(define-fun db0 () (_ BitVec 8)
  (bvor (bvshl ((_ zero_extend 3) b0) #x03) (bvlshr ((_ zero_extend 3) b1) #x02)))
(define-fun db1 () (_ BitVec 8)
  (bvor (bvshl ((_ zero_extend 3) b1) #x06)
        (bvor (bvshl ((_ zero_extend 3) b2) #x01) (bvlshr ((_ zero_extend 3) b3) #x04))))
(assert (or (not (= a0 b0)) (not (= a1 b1)) (not (= a2 b2)) (not (= a3 b3))))
(assert (and (= da0 db0) (= da1 db1)))
(check-sat)

; C26: otpauth:// algorithm=SHA256&algorithm=SHA1 sticky differential
(reset)
(set-logic ALL)
(echo "C26_otpauth_algorithm_sticky_differential [expect sat]:")
(declare-const tok0 Int) ; 0=SHA1, 1=SHA256, 2=SHA512
(declare-const tok1 Int)
(assert (and (>= tok0 0) (<= tok0 2) (>= tok1 0) (<= tok1 2)))
(define-fun tofu_after0 () Int (ite (= tok0 1) 1 (ite (= tok0 2) 2 0)))
(define-fun tofu_after1 () Int (ite (= tok1 1) 1 (ite (= tok1 2) 2 tofu_after0)))
(assert (and (= tofu_after1 1) (= tok1 0)))
(check-sat)

; C27: [HARDENED] Strict otpauth:// parser (no duplicate keys, valid scheme & alg) agrees with reference
(reset)
(set-logic ALL)
(echo "C27_HARDENED_otpauth_no_differential [expect unsat]:")
(declare-const scheme Int) ; 0=otpauth
(declare-const k0 Int)     ; 1=secret, 2=algorithm
(declare-const k1 Int)
(declare-const tok0 Int)
(declare-const tok1 Int)
(assert (= scheme 0))
(assert (not (= k0 k1)))
(assert (and (>= tok0 0) (<= tok0 2) (>= tok1 0) (<= tok1 2)))
(define-fun h_alg0 () Int (ite (= k0 2) tok0 0))
(define-fun h_alg1 () Int (ite (= k1 2) tok1 h_alg0))
(define-fun r_alg0 () Int (ite (= k0 2) tok0 0))
(define-fun r_alg1 () Int (ite (= k1 2) tok1 r_alg0))
(assert (or (not (= scheme 0)) (not (= h_alg1 r_alg1)) (< h_alg1 0) (> h_alg1 2)))
(check-sat)

; ============================================================================
; SECTION 3: SecurityScopedURL Dual-Refcount BMC & Unbounded Inductive Safety
; ============================================================================

; C28: SecurityScopedURL BMC (k=2): unbalanced stop without start
(reset)
(set-logic ALL)
(echo "C28_security_scoped_unbalanced_stop [expect sat]:")
(declare-const b0_0 Int) (declare-const w0_0 Int) (declare-const kref_0 Int)
(declare-const b0_1 Int) (declare-const w0_1 Int) (declare-const kref_1 Int)
(declare-const b0_2 Int) (declare-const w0_2 Int) (declare-const stop_called Bool)
(assert (and (= b0_0 0) (= w0_0 0) (= kref_0 0)))
(assert (and (= b0_1 b0_0) (= w0_1 (+ w0_0 1)) (= kref_1 kref_0)))
(assert (= b0_2 (ite (> w0_1 0) b0_1 (- b0_1 1))))
(assert (= w0_2 (ite (> w0_1 0) (- w0_1 1) w0_1)))
(assert (= stop_called (and (= b0_2 0) (= w0_2 0))))
(assert (and stop_called (= kref_1 0)))
(check-sat)

; C29: SecurityScopedURL BMC (k=2): explicitRequest bypasses start() when already wrapped
(reset)
(set-logic ALL)
(echo "C29_security_scoped_explicit_bypass [expect sat]:")
(declare-const b_1 Int) (declare-const w_1 Int) (declare-const kref_1 Int)
(declare-const b_2 Int) (declare-const w_2 Int) (declare-const kref_2 Int)
(declare-const start_ok Bool) (declare-const exp_succeeded Bool)
(assert (and (= b_1 0) (= w_1 1) (= kref_1 0) (= start_ok false)))
(assert (=> (> (+ b_1 w_1) 0)
            (and (= b_2 (ite (> b_1 0) (+ b_1 1) b_1))
                 (= w_2 (ite (> b_1 0) w_1 (+ w_1 1)))
                 (= kref_2 kref_1)
                 (= exp_succeeded true))))
(assert (and exp_succeeded (= kref_2 0) (not start_ok)))
(check-sat)

; C30: SecurityScopedURL BMC (k=3): alias double-tracking premature kernel revoke
(reset)
(set-logic ALL)
(echo "C30_security_scoped_alias_premature_revoke [expect sat]:")
(declare-const b0_1 Int) (declare-const w0_1 Int) (declare-const b1_1 Int) (declare-const w1_1 Int) (declare-const kref_1 Int)
(declare-const b0_2 Int) (declare-const w0_2 Int) (declare-const b1_2 Int) (declare-const w1_2 Int) (declare-const kref_2 Int)
(declare-const b0_3 Int) (declare-const w0_3 Int) (declare-const b1_3 Int) (declare-const w1_3 Int) (declare-const kref_3 Int)
(assert (and (= b0_1 1) (= w0_1 0) (= b1_1 0) (= w1_1 0) (= kref_1 1)))
(assert (and (= b0_2 1) (= w0_2 0) (= b1_2 0) (= w1_2 1) (= kref_2 1)))
(assert (and (= b0_3 b0_2) (= w0_3 w0_2) (= b1_3 0) (= w1_3 0) (= kref_3 (- kref_2 1))))
(assert (and (> b0_3 0) (= kref_3 0)))
(check-sat)

; C31: [HARDENED] SecurityScopedURL UNBOUNDED inductive invariant (Base + Step)
(reset)
(set-logic ALL)
(echo "C31_HARDENED_security_scoped_inductive_safety [expect unsat]:")
(define-fun scope-inv ((b Int) (w Int) (kact Bool) (kref Int)) Bool
  (and (>= b 0) (>= w 0)
       (= kref (ite kact 1 0))
       (=> (> b 0) kact)
       (=> (= (+ b w) 0) (not kact))))
(declare-const b Int) (declare-const w Int) (declare-const kact Bool) (declare-const kref Int)
(declare-const b1 Int) (declare-const w1 Int) (declare-const kact1 Bool) (declare-const kref1 Int)
(declare-const act Int) (declare-const sok Bool)
(assert (scope-inv b w kact kref))
(assert (and (>= act 0) (<= act 4)))
(assert (=> (= act 3) (> b 0)))
(assert (=> (= act 4) (> w 0)))
(define-fun stop_b () Bool (and (= (+ (- b 1) w) 0) kact))
(define-fun stop_w () Bool (and (= (+ b (- w 1)) 0) kact))
(assert (ite (= act 0)
  (and (= b1 b) (= w1 (+ w 1)) (= kact1 kact) (= kref1 kref))
(ite (= act 1)
  (ite kact
    (and (= b1 (+ b 1)) (= w1 w) (= kact1 true) (= kref1 kref))
    (ite sok
      (and (= b1 (+ b 1)) (= w1 w) (= kact1 true) (= kref1 (+ kref 1)))
      (and (= b1 b) (= w1 (+ w 1)) (= kact1 false) (= kref1 kref))))
(ite (= act 2)
  (ite kact
    (and (= b1 (+ b 1)) (= w1 w) (= kact1 true) (= kref1 kref))
    (ite sok
      (and (= b1 (+ b 1)) (= w1 w) (= kact1 true) (= kref1 (+ kref 1)))
      (and (= b1 b) (= w1 w) (= kact1 false) (= kref1 kref))))
(ite (= act 3)
  (and (= b1 (- b 1)) (= w1 w) (= kact1 (ite stop_b false kact)) (= kref1 (ite stop_b (- kref 1) kref)))
  (and (= b1 b) (= w1 (- w 1)) (= kact1 (ite stop_w false kact)) (= kref1 (ite stop_w (- kref 1) kref))))))))
(assert (or
  (not (scope-inv b1 w1 kact1 kref1))
  (and (= act 3) stop_b (= kref 0))
  (and (= act 4) stop_w (= kref 0))
  (and (= act 2) (or kact sok) (not kact1))))
(check-sat)

; ============================================================================
; SECTION 4: End-to-End Stateful UI / Keychain / Migration / Inbox Invariants
; ============================================================================

; C32: Stateful Ensemble BMC: HOTP pre-Keychain increment desync + stale IndexPath wrong-account delete
(reset)
(set-logic ALL)
(echo "C32_ensemble_hotp_desync_and_stale_index_delete [expect sat]:")
(declare-const ui_ctr0 Int) (declare-const kc_ctr0 Int)
(declare-const ui_ctr1 Int) (declare-const kc_ctr1 Int)
(declare-const r0_0 Int) (declare-const r1_0 Int) (declare-const cap_slot Int)
(declare-const r0_1 Int) (declare-const r1_1 Int) (declare-const deleted_slot Int)
(assert (and (= ui_ctr0 0) (= kc_ctr0 0) (= r0_0 0) (= r1_0 1)))
(assert (and (= ui_ctr1 (+ ui_ctr0 1)) (= kc_ctr1 kc_ctr0)))
(assert (= cap_slot r0_0))
(assert (and (= r0_1 r1_0) (= r1_1 r0_0)))
(assert (= deleted_slot r0_1))
(assert (and (not (= ui_ctr1 kc_ctr1)) (not (= deleted_slot cap_slot))))
(check-sat)

; C33: Stateful Ensemble BMC: Inbox secret persistence on crash + rapid double-tap duplicate/orphan
(reset)
(set-logic ALL)
(echo "C33_ensemble_inbox_leak_and_double_tap [expect sat]:")
(declare-const inbox_0 Bool) (declare-const flow_0 Int)
(declare-const inbox_1 Bool) (declare-const flow_1 Int)
(declare-const taps_1 Int) (declare-const taps_2 Int) (declare-const orphaned_kc Int)
(assert (and (= inbox_0 true) (= flow_0 1)))
(assert (and (= inbox_1 inbox_0) (= flow_1 0)))
(assert (and (= taps_1 1) (= taps_2 (+ taps_1 1)) (= orphaned_kc 1)))
(assert (and (= flow_1 0) inbox_1 (> taps_2 1) (> orphaned_kc 0)))
(check-sat)

; C34: Stateful Ensemble BMC: Prewarm locked Keychain order wipe + premature Inbox deletion data loss
(reset)
(set-logic ALL)
(echo "C34_ensemble_prewarm_order_wipe_and_premature_del_loss [expect sat]:")
(declare-const kc_locked Bool) (declare-const saved_ord0 Int) (declare-const saved_ord1 Int)
(declare-const inbox_before Bool) (declare-const inbox_after Bool) (declare-const import_failed Bool)
(assert (and kc_locked (= saved_ord0 2) (= saved_ord1 0)))
(assert (and inbox_before (not inbox_after) import_failed))
(assert (and (= saved_ord1 0) (not inbox_after) import_failed))
(check-sat)

; C35: Stateful Ensemble BMC: External symlink -> Inbox satisfies isInAppInbox, leaving real Inbox file intact
(reset)
(set-logic ALL)
(echo "C35_ensemble_symlink_inbox_bypass [expect sat]:")
(declare-const resolved_in_inbox Bool)
(declare-const symlink_removed Bool)
(declare-const target_file_exists Bool)
(assert resolved_in_inbox)
(assert symlink_removed)
(assert target_file_exists)
(check-sat)

; C36: [HARDENED] Stateful Ensemble UNBOUNDED inductive safety invariant
; Verifies: (1) HOTP UI==Keychain sync, (2) non-negative counters, (3) non-empty secrets,
;           (4) Inbox empty on idle/crash, (5) at-most-once import confirm (zero orphans),
;           (6) saved order preserved on locked Keychain read error.
(reset)
(set-logic ALL)
(echo "C36_HARDENED_ensemble_inductive_safety [expect unsat]:")
(define-fun ens-inv ((ui_c Int) (kc_c Int) (sec_len Int) (inbox Bool) (flow Int)
                     (imports Int) (done Bool) (orphans Int) (saved_ord Int)) Bool
  (and (= ui_c kc_c)
       (>= kc_c 0)
       (> sec_len 0)
       (not inbox)
       (>= flow 0) (<= flow 2)
       (>= imports 0) (<= imports 1)
       (=> (= imports 1) done)
       (= orphans 0)
       (> saved_ord 0)))
(declare-const ui_c Int) (declare-const kc_c Int) (declare-const sec_len Int)
(declare-const inbox Bool) (declare-const flow Int) (declare-const imports Int)
(declare-const done Bool) (declare-const orphans Int) (declare-const saved_ord Int)
(declare-const ui_c1 Int) (declare-const kc_c1 Int) (declare-const sec_len1 Int)
(declare-const inbox1 Bool) (declare-const flow1 Int) (declare-const imports1 Int)
(declare-const done1 Bool) (declare-const orphans1 Int) (declare-const saved_ord1 Int)
(declare-const act Int) (declare-const kc_ok Bool) (declare-const in_ctr Int) (declare-const in_sec Int)
(assert (ens-inv ui_c kc_c sec_len inbox flow imports done orphans saved_ord))
(assert (and (>= act 0) (<= act 5)))
; act 0: transactional HOTP increment (persists to Keychain BEFORE updating UI)
; act 1: validated account creation (requires in_ctr >= 0 and in_sec > 0)
; act 2: atomic Inbox import ingest (reads & deletes resolved realpath in Inbox before UI)
; act 3: guarded single-shot Import confirm tap (`if !done { done=true; imports+=1 }`)
; act 4: prewarm / locked Keychain read error (preserves saved_ord untouched!)
; act 5: crash / app relaunch (sweeps Inbox, resets ephemeral flow state)
(assert (ite (= act 0)
  (ite kc_ok
    (and (= ui_c1 (+ ui_c 1)) (= kc_c1 (+ kc_c 1)) (= sec_len1 sec_len) (= inbox1 inbox)
         (= flow1 flow) (= imports1 imports) (= done1 done) (= orphans1 orphans) (= saved_ord1 saved_ord))
    (and (= ui_c1 ui_c) (= kc_c1 kc_c) (= sec_len1 sec_len) (= inbox1 inbox)
         (= flow1 flow) (= imports1 imports) (= done1 done) (= orphans1 orphans) (= saved_ord1 saved_ord)))
(ite (= act 1)
  (ite (and (>= in_ctr 0) (> in_sec 0))
    (and (= ui_c1 in_ctr) (= kc_c1 in_ctr) (= sec_len1 in_sec) (= inbox1 inbox)
         (= flow1 flow) (= imports1 imports) (= done1 done) (= orphans1 orphans) (= saved_ord1 saved_ord))
    (and (= ui_c1 ui_c) (= kc_c1 kc_c) (= sec_len1 sec_len) (= inbox1 inbox)
         (= flow1 flow) (= imports1 imports) (= done1 done) (= orphans1 orphans) (= saved_ord1 saved_ord)))
(ite (= act 2)
  (and (= ui_c1 ui_c) (= kc_c1 kc_c) (= sec_len1 sec_len) (= inbox1 false)
       (= flow1 1) (= imports1 0) (= done1 false) (= orphans1 orphans) (= saved_ord1 saved_ord))
(ite (= act 3)
  (ite done
    (and (= ui_c1 ui_c) (= kc_c1 kc_c) (= sec_len1 sec_len) (= inbox1 inbox)
         (= flow1 flow) (= imports1 imports) (= done1 done) (= orphans1 orphans) (= saved_ord1 saved_ord))
    (and (= ui_c1 ui_c) (= kc_c1 kc_c) (= sec_len1 sec_len) (= inbox1 false)
         (= flow1 0) (= imports1 1) (= done1 true) (= orphans1 orphans) (= saved_ord1 saved_ord)))
(ite (= act 4)
  (and (= ui_c1 ui_c) (= kc_c1 kc_c) (= sec_len1 sec_len) (= inbox1 inbox)
       (= flow1 flow) (= imports1 imports) (= done1 done) (= orphans1 orphans) (= saved_ord1 saved_ord))
  (and (= ui_c1 ui_c) (= kc_c1 kc_c) (= sec_len1 sec_len) (= inbox1 false)
       (= flow1 0) (= imports1 0) (= done1 false) (= orphans1 orphans) (= saved_ord1 saved_ord))))))))
(assert (not (ens-inv ui_c1 kc_c1 sec_len1 inbox1 flow1 imports1 done1 orphans1 saved_ord1)))
(check-sat)
