<!-- SPDX-License-Identifier: ISC -->
# Tofu Formal Verification Suite

Machine-checked formal verification models and proofs accompanying [`docs/SECURITY_ASSESSMENT.md`](../docs/SECURITY_ASSESSMENT.md). Every module models both:
1. **Refutations (counterexamples / minimal attack traces)** against Tofu `6705de1`, and
2. **Hardened specifications & safety proofs** (structural induction over all finite traces, canonical injectivity, bit-precise totality, and Hoare/refinement invariants).

All proof files contain zero `sorry`, zero `Admitted`, zero custom `axiom`s, zero `assume`, zero `{:verify false}`, and zero `#eval` escapes.

## Layout

- [`lean/`](./lean/) — **Lean 4.37.0** (113 theorems across 4 modules, core `Init` only)
- [`rocq/TofuSecurityHOL.v`](./rocq/TofuSecurityHOL.v) — **Rocq / Coq 9.3.0** Higher-Order Logic / CIC (80 theorems & lemmas, 40/40 `Closed under the global context`)
- [`dafny/TofuStatefulVerify.dfy`](./dafny/TofuStatefulVerify.dfy) — **Dafny 4.11.0** Z3-discharged Hoare/refinement verification (92 verified obligations)
- [`smt/verify_tofu_z3.py`](./smt/verify_tofu_z3.py) — **Z3 5.5.0** Python BV64/BV32/FP32/FP64 + stateful bounded model checker (66 checks)
- [`smt/tofu_invariants.smt2`](./smt/tofu_invariants.smt2) — Standalone **SMT-LIB 2.6** dual-solver suite verified identically by **Z3 5.5.0** and **cvc5 1.5.0** (36 checks)

## Reproducing All Verification Checks

```bash
# 1. Lean 4.37.0 (113 theorems)
(cd formal/lean && lake build)

# 2. Rocq / Coq 9.3.0 HOL (80 theorems & lemmas, zero-axiom Print Assumptions)
coqc formal/rocq/TofuSecurityHOL.v

# 3. Dafny 4.11.0 Hoare/Refinement (92 verified obligations)
dafny verify formal/dafny/TofuStatefulVerify.dfy

# 4. Z3 5.5.0 Python BMC + BV/FP suite (66/66 checks)
python3 formal/smt/verify_tofu_z3.py

# 5. Dual-solver SMT-LIB 2.6 cross-verification (36/36 exact match)
diff -u <(z3 formal/smt/tofu_invariants.smt2 | grep -E '^(sat|unsat)$') \
        <(cvc5 formal/smt/tofu_invariants.smt2 | grep -E '^(sat|unsat)$')
```
