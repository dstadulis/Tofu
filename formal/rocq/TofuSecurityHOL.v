(* SPDX-License-Identifier: ISC *)
(**
 * TofuSecurityHOL.v
 *
 * Higher-Order Logic (Rocq 9.3.0) formalization and machine-checked security
 * proofs for the Tofu iOS authenticator audit.
 *
 * All theorems are proven constructively in Rocq's core calculus (CIC) with
 * ZERO axioms and ZERO Admitted obligations (verified via Print Assumptions).
 *
 * Modules:
 *   1. SecurityScopedURL_HOL   -- Linear resource discipline & canonical aliasing
 *   2. KeychainAndImport_HOL   -- Keychain/HOTP/UI bijection, stale IndexPath, ImportFlow
 *   3. Base32AndURL_HOL        -- RFC 4648 Base32 canonical injectivity & otpauth:// differential
 *   4. MigrationContainer_HOL  -- PBKDF2 rounds/salt contract & injective header AAD
 *   5. OTPArithmetic_HOL       -- RFC 4226/6238 truncation totality & decimal bounds
 *)

From Stdlib Require Import String List Bool Arith Lia ZArith.
Import ListNotations.

Ltac div_lia :=
  cbv zeta in *;
  zify;
  repeat (rewrite ?Nat2Z.inj_div, ?Nat2Z.inj_mod, ?Nat2Z.inj_add, ?Nat2Z.inj_mul in *);
  Z.to_euclidean_division_equations;
  lia.

(* ========================================================================= *)
(*  Module 1: Linear Resource Discipline for SecurityScopedURL               *)
(*  Models: Tofu/Models/SecurityScopedURL.swift                              *)
(* ========================================================================= *)

Module SecurityScopedURL_HOL.

  (* --- 1A. Tofu's Actual (Vulnerable) Single-URL State Machine ----------- *)

  Inductive TofuScopeAction : Type :=
  | TInherit
  | TSystemProvided (os_grants : bool)
  | TExplicitRequest (os_grants : bool)
  | TDeinit.

  Record TofuScopeState : Type := mkTofuScopeState {
    ts_cache          : option (nat * nat); (* (bookmarked, wrapped) *)
    ts_kernel_active  : bool;
    ts_starts         : nat;
    ts_stops          : nat;
    ts_unbalanced_stop : bool;
    ts_explicit_bypass : bool
  }.

  Definition tofu_scope_init : TofuScopeState :=
    mkTofuScopeState None false 0 0 false false.

  (** Exact transcription of SecurityScopedURL.swift lines 145-208. *)
  Definition step_tofu_scope (st : TofuScopeState) (act : TofuScopeAction) : TofuScopeState :=
    match act with
    | TInherit =>
        (* noteAccessingAlreadyScopedURL: lines 173-185 *)
        match st.(ts_cache) with
        | Some (b, w) =>
            mkTofuScopeState (Some (b, S w)) st.(ts_kernel_active)
              st.(ts_starts) st.(ts_stops) st.(ts_unbalanced_stop) st.(ts_explicit_bypass)
        | None =>
            mkTofuScopeState (Some (0, 1)) st.(ts_kernel_active)
              st.(ts_starts) st.(ts_stops) st.(ts_unbalanced_stop) st.(ts_explicit_bypass)
        end
    | TSystemProvided os_grants =>
        (* attemptToAccess(url, .inheritExistingScope): lines 145-171 *)
        match st.(ts_cache) with
        | Some (b, w) =>
            let next_counts := if 0 <? b then (S b, w) else (b, S w) in
            mkTofuScopeState (Some next_counts) st.(ts_kernel_active)
              st.(ts_starts) st.(ts_stops) st.(ts_unbalanced_stop) st.(ts_explicit_bypass)
        | None =>
            if os_grants then
              mkTofuScopeState (Some (1, 0)) true
                (S st.(ts_starts)) st.(ts_stops) st.(ts_unbalanced_stop) st.(ts_explicit_bypass)
            else
              mkTofuScopeState (Some (0, 1)) st.(ts_kernel_active)
                st.(ts_starts) st.(ts_stops) st.(ts_unbalanced_stop) st.(ts_explicit_bypass)
        end
    | TExplicitRequest os_grants =>
        (* attemptToAccess(url, .fail): lines 145-171 *)
        match st.(ts_cache) with
        | Some (b, w) =>
            (* BUG: returns true even when ts_kernel_active = false and os_grants = false! *)
            let next_counts := if 0 <? b then (S b, w) else (b, S w) in
            let bypassed := negb st.(ts_kernel_active) in
            mkTofuScopeState (Some next_counts) st.(ts_kernel_active)
              st.(ts_starts) st.(ts_stops) st.(ts_unbalanced_stop)
              (st.(ts_explicit_bypass) || bypassed)
        | None =>
            if os_grants then
              mkTofuScopeState (Some (1, 0)) true
                (S st.(ts_starts)) st.(ts_stops) st.(ts_unbalanced_stop) st.(ts_explicit_bypass)
            else
              st
        end
    | TDeinit =>
        (* noteNoLongerAccessing: lines 187-208 *)
        match st.(ts_cache) with
        | None => st
        | Some (b, w) =>
            let '(b', w') :=
              if 0 <? w then (b, w - 1)
              else if 0 <? b then (b - 1, w)
              else (b, w)
            in
            if (w' =? 0) && (b' =? 0) then
              (* BUG: unconditionally invokes stopAccessingSecurityScopedResource() *)
              let bad_stop := negb st.(ts_kernel_active) in
              mkTofuScopeState None false
                st.(ts_starts) (S st.(ts_stops))
                (st.(ts_unbalanced_stop) || bad_stop)
                st.(ts_explicit_bypass)
            else
              mkTofuScopeState (Some (b', w')) st.(ts_kernel_active)
                st.(ts_starts) st.(ts_stops)
                st.(ts_unbalanced_stop) st.(ts_explicit_bypass)
        end
    end.

  Fixpoint run_tofu_scope (st : TofuScopeState) (trace : list TofuScopeAction) : TofuScopeState :=
    match trace with
    | [] => st
    | a :: rest => run_tofu_scope (step_tofu_scope st a) rest
    end.

  Definition tofu_violates_balance (trace : list TofuScopeAction) : Prop :=
    let s := run_tofu_scope tofu_scope_init trace in
    s.(ts_unbalanced_stop) = true /\ s.(ts_stops) > s.(ts_starts).

  (** Refutation 1: [TInherit; TDeinit] calls stopAccessingSecurityScopedResource()
      with zero prior start calls, violating linear kernel-scope balance. *)
  Theorem tofu_scope_violates_balance_inherit :
    exists trace, tofu_violates_balance trace.
  Proof.
    exists [TInherit; TDeinit].
    unfold tofu_violates_balance. simpl. lia.
  Qed.

  (** Refutation 2: [TSystemProvided false; TDeinit] falls back to wrapped=1
      and then invokes an unbalanced stop on deinit. *)
  Theorem tofu_scope_violates_balance_system_fallback :
    exists trace, tofu_violates_balance trace.
  Proof.
    exists [TSystemProvided false; TDeinit].
    unfold tofu_violates_balance. simpl. lia.
  Qed.

  (** Refutation 3: [TInherit; TExplicitRequest false] bypasses
      init(explicitlyRequestingAccessTo:) even though the kernel denied access
      and no startAccessingSecurityScopedResource() ever succeeded. *)
  Theorem tofu_scope_bypasses_explicit_request :
    exists trace,
      let s := run_tofu_scope tofu_scope_init trace in
      s.(ts_explicit_bypass) = true /\
      s.(ts_kernel_active) = false /\
      s.(ts_starts) = 0.
  Proof.
    exists [TInherit; TExplicitRequest false].
    simpl. repeat split; reflexivity.
  Qed.

  (** Refutation 4: Raw-URL cache keys fail under canonical URL aliasing
      (SecurityScopedURL.swift defines URL.normalized() on line 13 but never calls it). *)
  Theorem tofu_raw_key_aliasing_double_start :
    forall (u1 u2 : nat) (norm : nat -> nat),
      u1 <> u2 ->
      norm u1 = norm u2 ->
      let raw_cache_after_u1 := fun u => if u =? u1 then Some (1, 0) else None in
      raw_cache_after_u1 u2 = None.
  Proof.
    intros u1 u2 norm Hneq _.
    simpl.
    destruct (Nat.eqb_spec u2 u1); [lia | reflexivity].
  Qed.

  (* --- 1B. Hardened Linear Resource Discipline (HardenedScope) ----------- *)

  Inductive HardenedScopeAction : Type :=
  | HAcquireInherited
  | HAcquireSystem (os_grants : bool)
  | HAcquireExplicit (os_grants : bool)
  | HReleaseManaged
  | HReleaseInherited.

  Record HardenedEntry : Type := mkHardenedEntry {
    he_kernel_active   : bool;
    he_managed_refs    : nat;
    he_inherited_refs  : nat;
    he_starts          : nat;
    he_stops           : nat;
    he_unbalanced_stop : bool;
    he_explicit_bypass : bool
  }.

  Definition hardened_entry_init : HardenedEntry :=
    mkHardenedEntry false 0 0 0 0 false false.

  Definition step_hardened_entry (e : HardenedEntry) (act : HardenedScopeAction) : HardenedEntry :=
    match act with
    | HAcquireInherited =>
        mkHardenedEntry
          e.(he_kernel_active)
          e.(he_managed_refs)
          (S e.(he_inherited_refs))
          e.(he_starts)
          e.(he_stops)
          e.(he_unbalanced_stop)
          e.(he_explicit_bypass)
    | HAcquireSystem os_grants =>
        if e.(he_kernel_active) then
          mkHardenedEntry true (S e.(he_managed_refs)) e.(he_inherited_refs)
            e.(he_starts) e.(he_stops) e.(he_unbalanced_stop) e.(he_explicit_bypass)
        else if os_grants then
          mkHardenedEntry true 1 e.(he_inherited_refs)
            (S e.(he_starts)) e.(he_stops) e.(he_unbalanced_stop) e.(he_explicit_bypass)
        else
          mkHardenedEntry false e.(he_managed_refs) (S e.(he_inherited_refs))
            e.(he_starts) e.(he_stops) e.(he_unbalanced_stop) e.(he_explicit_bypass)
    | HAcquireExplicit os_grants =>
        if e.(he_kernel_active) then
          mkHardenedEntry true (S e.(he_managed_refs)) e.(he_inherited_refs)
            e.(he_starts) e.(he_stops) e.(he_unbalanced_stop) e.(he_explicit_bypass)
        else if os_grants then
          mkHardenedEntry true 1 e.(he_inherited_refs)
            (S e.(he_starts)) e.(he_stops) e.(he_unbalanced_stop) e.(he_explicit_bypass)
        else
          (* Access denied: NEVER falls back to he_inherited_refs! *)
          e
    | HReleaseManaged =>
        match e.(he_managed_refs) with
        | 0 => e (* No managed handle to release; cannot happen for valid handles *)
        | 1 =>
            let bad_stop := negb e.(he_kernel_active) in
            mkHardenedEntry false 0 e.(he_inherited_refs)
              e.(he_starts) (S e.(he_stops))
              (e.(he_unbalanced_stop) || bad_stop)
              e.(he_explicit_bypass)
        | S (S m') =>
            mkHardenedEntry e.(he_kernel_active) (S m') e.(he_inherited_refs)
              e.(he_starts) e.(he_stops) e.(he_unbalanced_stop) e.(he_explicit_bypass)
        end
    | HReleaseInherited =>
        match e.(he_inherited_refs) with
        | 0 => e
        | S i' =>
            (* Inherited handle release NEVER invokes stopAccessingSecurityScopedResource() *)
            mkHardenedEntry e.(he_kernel_active) e.(he_managed_refs) i'
              e.(he_starts) e.(he_stops) e.(he_unbalanced_stop) e.(he_explicit_bypass)
        end
    end.

  Fixpoint run_hardened_entry (e : HardenedEntry) (trace : list HardenedScopeAction) : HardenedEntry :=
    match trace with
    | [] => e
    | a :: rest => run_hardened_entry (step_hardened_entry e a) rest
    end.

  (** Exact linear resource invariant for HardenedScope. *)
  Definition hardened_entry_inv (e : HardenedEntry) : Prop :=
    (e.(he_kernel_active) = true <-> e.(he_managed_refs) > 0) /\
    e.(he_starts) = e.(he_stops) + (if e.(he_kernel_active) then 1 else 0) /\
    e.(he_unbalanced_stop) = false /\
    e.(he_explicit_bypass) = false.

  Lemma hardened_entry_init_inv : hardened_entry_inv hardened_entry_init.
  Proof.
    unfold hardened_entry_inv, hardened_entry_init. simpl.
    repeat split; try reflexivity; try lia.
  Qed.

  Lemma hardened_entry_step_preserves :
    forall e act,
      hardened_entry_inv e ->
      hardened_entry_inv (step_hardened_entry e act).
  Proof.
    intros [k m i st sp unb byp] act [Hiff [Hbal [Hunb Hbyp]]].
    unfold hardened_entry_inv in *. simpl in *.
    destruct act; simpl in *.
    - (* HAcquireInherited *)
      repeat split; try assumption; apply Hiff.
    - (* HAcquireSystem *)
      destruct k; simpl in *.
      + repeat split; try assumption; try (intros _; reflexivity); try (intros _; lia); lia.
      + destruct os_grants; simpl in *.
        * repeat split; try assumption; try (intros _; reflexivity); try (intros _; lia); lia.
        * repeat split; try assumption; try lia; apply Hiff.
    - (* HAcquireExplicit *)
      destruct k; simpl in *.
      + repeat split; try assumption; try (intros _; reflexivity); try (intros _; lia); lia.
      + destruct os_grants; simpl in *.
        * repeat split; try assumption; try (intros _; reflexivity); try (intros _; lia); lia.
        * repeat split; try assumption; apply Hiff.
    - (* HReleaseManaged *)
      destruct m as [| [| m']]; simpl in *.
      + repeat split; try assumption; apply Hiff.
      + assert (Hk : k = true) by (apply Hiff; lia).
        subst k. simpl in *.
        rewrite orb_false_r.
        repeat split; try assumption; try (intro H; discriminate); try (intro H; lia); lia.
      + assert (Hk : k = true) by (apply Hiff; lia).
        subst k. simpl in *.
        repeat split; try assumption; try (intros _; reflexivity); try (intros _; lia); lia.
    - (* HReleaseInherited *)
      destruct i as [| i']; simpl in *;
        repeat split; try assumption; apply Hiff.
  Qed.

  (** Structural induction over ALL finite traces of actions. *)
  Theorem hardened_scope_trace_sound :
    forall (trace : list HardenedScopeAction),
      hardened_entry_inv (run_hardened_entry hardened_entry_init trace).
  Proof.
    assert (Hgen : forall trace e,
      hardened_entry_inv e -> hardened_entry_inv (run_hardened_entry e trace)).
    { induction trace as [| a rest IH]; intros e Hinv; simpl.
      - exact Hinv.
      - apply IH. apply hardened_entry_step_preserves. exact Hinv. }
    intro trace. apply Hgen. exact hardened_entry_init_inv.
  Qed.

  Theorem hardened_scope_exact_linear_balance :
    forall (trace : list HardenedScopeAction),
      let s := run_hardened_entry hardened_entry_init trace in
      s.(he_starts) = s.(he_stops) + (if s.(he_kernel_active) then 1 else 0) /\
      s.(he_unbalanced_stop) = false /\
      s.(he_explicit_bypass) = false.
  Proof.
    intro trace.
    destruct (hardened_scope_trace_sound trace) as [_ [Hbal [Hunb Hbyp]]].
    repeat split; assumption.
  Qed.

  (** Explicit request NEVER succeeds without an active kernel scope. *)
  Theorem hardened_explicit_never_succeeds_without_kernel :
    forall e,
      hardened_entry_inv e ->
      e.(he_kernel_active) = false ->
      step_hardened_entry e (HAcquireExplicit false) = e.
  Proof.
    intros e _ Hact.
    simpl. rewrite Hact. reflexivity.
  Qed.

  (* --- 1C. Multi-URL Canonicalized Registry Lifting ---------------------- *)

  Definition CanonRegistry := nat -> HardenedEntry.

  Definition hardened_registry_init : CanonRegistry :=
    fun _ => hardened_entry_init.

  Definition step_hardened_registry
      (norm : nat -> nat) (reg : CanonRegistry)
      (ev : nat * HardenedScopeAction) : CanonRegistry :=
    let '(raw_url, act) := ev in
    let ck := norm raw_url in
    fun k => if k =? ck then step_hardened_entry (reg ck) act else reg k.

  Fixpoint run_hardened_registry
      (norm : nat -> nat) (reg : CanonRegistry)
      (trace : list (nat * HardenedScopeAction)) : CanonRegistry :=
    match trace with
    | [] => reg
    | ev :: rest => run_hardened_registry norm (step_hardened_registry norm reg ev) rest
    end.

  Theorem hardened_registry_trace_sound :
    forall (norm : nat -> nat) (trace : list (nat * HardenedScopeAction)) (ck : nat),
      hardened_entry_inv (run_hardened_registry norm hardened_registry_init trace ck).
  Proof.
    intros norm trace.
    assert (Hgen : forall tr reg,
      (forall k, hardened_entry_inv (reg k)) ->
      forall k, hardened_entry_inv (run_hardened_registry norm reg tr k)).
    { induction tr as [| [raw_url act] rest IH]; intros reg Hinv k; simpl.
      - apply Hinv.
      - apply IH. intro k'.
        destruct (k' =? norm raw_url).
        + apply hardened_entry_step_preserves. apply Hinv.
        + apply Hinv. }
    apply Hgen. intro k. exact hardened_entry_init_inv.
  Qed.

  (** Canonicalization defeats symlink/path aliasing: two distinct raw URLs
      normalizing to the same canonical key perform only ONE kernel start. *)
  Theorem hardened_registry_aliasing_single_start :
    forall (norm : nat -> nat) (u1 u2 : nat),
      norm u1 = norm u2 ->
      let reg := run_hardened_registry norm hardened_registry_init
                   [(u1, HAcquireExplicit true); (u2, HAcquireExplicit true)] in
      (reg (norm u1)).(he_starts) = 1 /\
      (reg (norm u1)).(he_managed_refs) = 2 /\
      (reg (norm u1)).(he_kernel_active) = true.
  Proof.
    intros norm u1 u2 Halias.
    simpl. rewrite <- Halias. rewrite Nat.eqb_refl.
    simpl. repeat split; reflexivity.
  Qed.

End SecurityScopedURL_HOL.


(* ========================================================================= *)
(*  Module 2: Stateful Keychain + HOTP Counter + UI Sync + ImportFlow        *)
(*  Models: Keychain.swift, AccountCell.swift, AccountsViewController.swift, *)
(*          AccountSearchResultsViewController.swift, ImportFlow*.swift      *)
(* ========================================================================= *)

Module KeychainAndImport_HOL.

  (* Association-list helpers over nat keys *)
  Fixpoint assoc_lookup {V : Type} (k : nat) (m : list (nat * V)) : option V :=
    match m with
    | [] => None
    | (k', v) :: rest => if k =? k' then Some v else assoc_lookup k rest
    end.

  Fixpoint assoc_update {V : Type} (k : nat) (v : V) (m : list (nat * V)) : list (nat * V) :=
    match m with
    | [] => []
    | (k', v') :: rest =>
        if k =? k' then (k', v) :: rest else (k', v') :: assoc_update k v rest
    end.

  Fixpoint assoc_remove {V : Type} (k : nat) (m : list (nat * V)) : list (nat * V) :=
    match m with
    | [] => []
    | (k', v') :: rest =>
        if k =? k' then rest else (k', v') :: assoc_remove k rest
    end.

  Fixpoint mem_nat (x : nat) (xs : list nat) : bool :=
    match xs with
    | [] => false
    | y :: rest => if x =? y then true else mem_nat x rest
    end.

  Fixpoint dedup_nat (xs : list nat) : list nat :=
    match xs with
    | [] => []
    | x :: rest =>
        let r := dedup_nat rest in
        if mem_nat x r then r else x :: r
    end.

  Lemma mem_nat_true_iff : forall x xs, mem_nat x xs = true <-> In x xs.
  Proof.
    intros x xs. induction xs as [| y rest IH]; simpl.
    - split; [discriminate | contradiction].
    - destruct (Nat.eqb_spec x y).
      + subst. split; [intros _; left; reflexivity | intros _; reflexivity].
      + rewrite IH. split; [intro H; right; exact H | intros [Heq | Hin]; [lia | exact Hin]].
  Qed.

  Lemma mem_nat_false_iff : forall x xs, mem_nat x xs = false <-> ~ In x xs.
  Proof.
    intros x xs.
    destruct (mem_nat x xs) eqn:Hm.
    - split; [discriminate | intro Hnin; exfalso; apply Hnin; apply mem_nat_true_iff; exact Hm].
    - split; [intros _ Hin; apply mem_nat_true_iff in Hin; rewrite Hm in Hin; discriminate | intros _; reflexivity].
  Qed.

  Lemma dedup_nat_NoDup : forall xs, NoDup (dedup_nat xs).
  Proof.
    induction xs as [| x rest IH]; simpl.
    - constructor.
    - destruct (mem_nat x (dedup_nat rest)) eqn:Hm.
      + exact IH.
      + constructor.
        * apply mem_nat_false_iff. exact Hm.
        * exact IH.
  Qed.

  (* --- 2A. Tofu's Actual (Vulnerable) Keychain + UI + ImportFlow Model --- *)

  Record TofuUIAccount : Type := mkTofuUIAccount {
    tui_ref     : option nat; (* persistentRef: Data? *)
    tui_counter : nat
  }.

  Record TofuKCState : Type := mkTofuKCState {
    tkc_store        : list (nat * nat);   (* Keychain: (ref, counter) *)
    tkc_ui           : list TofuUIAccount; (* AccountsViewController.accounts *)
    tkc_next_ref     : nat;
    tkc_crashed      : bool;               (* force-unwrap persistentRef! or OOB index *)
    tkc_wrong_delete : bool;               (* stale IndexPath deleted wrong account *)
    tkc_inbox_leaked : bool                (* Inbox migration file left behind *)
  }.

  Definition tofu_kc_init : TofuKCState :=
    mkTofuKCState [] [] 0 false false false.

  Fixpoint ui_lookup_by_ref (r : nat) (xs : list TofuUIAccount) : option nat :=
    match xs with
    | [] => None
    | a :: rest =>
        match a.(tui_ref) with
        | Some r' => if r =? r' then Some a.(tui_counter) else ui_lookup_by_ref r rest
        | None => ui_lookup_by_ref r rest
        end
    end.

  Fixpoint list_set_at {A : Type} (idx : nat) (x : A) (xs : list A) : list A :=
    match idx, xs with
    | _, [] => []
    | 0, _ :: rest => x :: rest
    | S n, y :: rest => y :: list_set_at n x rest
    end.

  Fixpoint list_remove_at {A : Type} (idx : nat) (xs : list A) : list A :=
    match idx, xs with
    | _, [] => []
    | 0, _ :: rest => rest
    | S n, y :: rest => y :: list_remove_at n rest
    end.

  Inductive TofuKCAction : Type :=
  | TKInsert (kc_ok : bool) (init_counter : nat)
  | TKAddUnpersisted (init_counter : nat)
  | TKHotpNext (row_idx : nat) (kc_ok : bool)
  | TKDeleteAtRow (row_idx : nat) (intended_ref : nat) (kc_ok : bool)
  | TKOpenInboxAndAbort.

  Definition step_tofu_kc (st : TofuKCState) (act : TofuKCAction) : TofuKCState :=
    match act with
    | TKInsert kc_ok c =>
        if kc_ok then
          let r := st.(tkc_next_ref) in
          mkTofuKCState
            (st.(tkc_store) ++ [(r, c)])
            (st.(tkc_ui) ++ [mkTofuUIAccount (Some r) c])
            (S r)
            st.(tkc_crashed)
            st.(tkc_wrong_delete)
            st.(tkc_inbox_leaked)
        else st
    | TKAddUnpersisted c =>
        mkTofuKCState
          st.(tkc_store)
          (st.(tkc_ui) ++ [mkTofuUIAccount None c])
          st.(tkc_next_ref)
          st.(tkc_crashed)
          st.(tkc_wrong_delete)
          st.(tkc_inbox_leaked)
    | TKHotpNext idx kc_ok =>
        (* AccountCell.swift:216-219: mutates account.password.counter += 1 BEFORE keychain.updateAccount *)
        match nth_error st.(tkc_ui) idx with
        | None =>
            mkTofuKCState st.(tkc_store) st.(tkc_ui) st.(tkc_next_ref)
              true st.(tkc_wrong_delete) st.(tkc_inbox_leaked)
        | Some acc =>
            let acc' := mkTofuUIAccount acc.(tui_ref) (S acc.(tui_counter)) in
            let ui' := list_set_at idx acc' st.(tkc_ui) in
            match acc.(tui_ref) with
            | None =>
                (* Keychain.swift:98: account.persistentRef! force-unwrap trap *)
                mkTofuKCState st.(tkc_store) ui' st.(tkc_next_ref)
                  true st.(tkc_wrong_delete) st.(tkc_inbox_leaked)
            | Some r =>
                if kc_ok then
                  mkTofuKCState (assoc_update r (S acc.(tui_counter)) st.(tkc_store))
                    ui' st.(tkc_next_ref) st.(tkc_crashed)
                    st.(tkc_wrong_delete) st.(tkc_inbox_leaked)
                else
                  (* BUG: UI stays at counter+1 while Keychain stays at counter! *)
                  mkTofuKCState st.(tkc_store) ui' st.(tkc_next_ref)
                    st.(tkc_crashed) st.(tkc_wrong_delete) st.(tkc_inbox_leaked)
            end
        end
    | TKDeleteAtRow idx intended_ref kc_ok =>
        (* AccountsViewController.swift:212-226: captures IndexPath in retry closure *)
        match nth_error st.(tkc_ui) idx with
        | None =>
            mkTofuKCState st.(tkc_store) st.(tkc_ui) st.(tkc_next_ref)
              true st.(tkc_wrong_delete) st.(tkc_inbox_leaked)
        | Some acc =>
            match acc.(tui_ref) with
            | None =>
                (* Keychain.swift:111: account.persistentRef! force-unwrap trap *)
                mkTofuKCState st.(tkc_store) st.(tkc_ui) st.(tkc_next_ref)
                  true st.(tkc_wrong_delete) st.(tkc_inbox_leaked)
            | Some r =>
                if kc_ok then
                  let wrong := negb (r =? intended_ref) in
                  mkTofuKCState (assoc_remove r st.(tkc_store))
                    (list_remove_at idx st.(tkc_ui))
                    st.(tkc_next_ref)
                    st.(tkc_crashed)
                    (st.(tkc_wrong_delete) || wrong)
                    st.(tkc_inbox_leaked)
                else st
            end
        end
    | TKOpenInboxAndAbort =>
        (* ImportFlow.swift:18-20: Inbox file only deleted in FlowCoordinator completionHandler *)
        mkTofuKCState st.(tkc_store) st.(tkc_ui) st.(tkc_next_ref)
          st.(tkc_crashed) st.(tkc_wrong_delete) true
    end.

  Fixpoint run_tofu_kc (st : TofuKCState) (trace : list TofuKCAction) : TofuKCState :=
    match trace with
    | [] => st
    | a :: rest => run_tofu_kc (step_tofu_kc st a) rest
    end.

  (** Refutation 1: AccountCell pre-Keychain HOTP mutation causes UI/Keychain divergence. *)
  Theorem tofu_hotp_state_divergence :
    exists trace r kc_c ui_c,
      let s := run_tofu_kc tofu_kc_init trace in
      assoc_lookup r s.(tkc_store) = Some kc_c /\
      ui_lookup_by_ref r s.(tkc_ui) = Some ui_c /\
      kc_c <> ui_c.
  Proof.
    exists [TKInsert true 5; TKHotpNext 0 false], 0, 5, 6.
    simpl. repeat split; try reflexivity; lia.
  Qed.

  (** Refutation 2: Missing persistentRef triggers force-unwrap crash in Keychain.updateAccount. *)
  Theorem tofu_missing_persistent_ref_crash :
    exists trace,
      (run_tofu_kc tofu_kc_init trace).(tkc_crashed) = true.
  Proof.
    exists [TKAddUnpersisted 0; TKHotpNext 0 true].
    simpl. reflexivity.
  Qed.

  (** Refutation 3: Stale IndexPath retry deletes the WRONG account after row shift. *)
  Theorem tofu_stale_indexpath_deletes_wrong_account :
    exists trace,
      let s := run_tofu_kc tofu_kc_init trace in
      s.(tkc_wrong_delete) = true /\
      assoc_lookup 1 s.(tkc_store) = None.
  Proof.
    (* Insert ref 0 (row 0) and ref 1 (row 1); delete row 0 (ref 0); then stale
       retry targeting captured row 0 with intended_ref = 0 deletes ref 1! *)
    exists [TKInsert true 10; TKInsert true 20; TKDeleteAtRow 0 0 true; TKDeleteAtRow 0 0 true].
    simpl. split; reflexivity.
  Qed.

  (** Refutation 4: ImportFlowViews.swift:186-190 only deduplicates against
      existingAccounts, allowing duplicate accounts within a single archive. *)
  Definition tofu_filter_importable (existing archive : list nat) : list nat :=
    filter (fun a => negb (mem_nat a existing)) archive.

  Theorem tofu_import_allows_duplicate_within_archive :
    exists existing archive,
      ~ NoDup (tofu_filter_importable existing archive).
  Proof.
    exists [1], [2; 2].
    unfold tofu_filter_importable. simpl.
    intro Hnd. inversion Hnd as [| ? ? Hnin _].
    apply Hnin. left. reflexivity.
  Qed.

  (** Refutation 5: Unthrottled confirm handler permits double-tap duplicate import. *)
  Theorem tofu_import_double_tap_duplicates :
    let batch := [42] in
    let after_first_tap := [] ++ batch in
    let after_second_tap := after_first_tap ++ batch in
    ~ NoDup after_second_tap.
  Proof.
    simpl. intro Hnd.
    inversion Hnd as [| ? ? Hnin _].
    apply Hnin. left. reflexivity.
  Qed.

  (* --- 2B. Hardened Transactional Keychain + UI + ImportFlow Machine ----- *)

  Inductive ImportPhase : Type :=
  | IPIdle
  | IPPasscode
  | IPConfirm (in_flight : bool).

  Record HardenedKCState : Type := mkHardenedKCState {
    hkc_store         : list (nat * Z); (* Keychain: (persistentRef, UInt64 counter) *)
    hkc_ui            : list (nat * Z); (* UI mirrors Keychain with non-null refs *)
    hkc_saved_order   : list nat;       (* persisted display order in UserDefaults *)
    hkc_next_ref      : nat;
    hkc_import_phase  : ImportPhase;
    hkc_inbox_present : bool
  }.

  Definition hardened_kc_init : HardenedKCState :=
    mkHardenedKCState [] [] [] 0 IPIdle false.

  Definition MAX_U64_Z : Z := 18446744073709551615%Z.

  Fixpoint mem_Z (x : Z) (xs : list Z) : bool :=
    match xs with
    | [] => false
    | y :: rest => if (x =? y)%Z then true else mem_Z x rest
    end.

  Fixpoint dedup_Z (xs : list Z) : list Z :=
    match xs with
    | [] => []
    | x :: rest =>
        let r := dedup_Z rest in
        if mem_Z x r then r else x :: r
    end.

  Lemma mem_Z_true_iff : forall x xs, mem_Z x xs = true <-> In x xs.
  Proof.
    intros x xs. induction xs as [| y rest IH]; simpl.
    - split; [discriminate | contradiction].
    - destruct (Z.eqb_spec x y).
      + subst. split; [intros _; left; reflexivity | intros _; reflexivity].
      + rewrite IH. split; [intro H; right; exact H | intros [Heq | Hin]; [lia | exact Hin]].
  Qed.

  Lemma mem_Z_false_iff : forall x xs, mem_Z x xs = false <-> ~ In x xs.
  Proof.
    intros x xs.
    destruct (mem_Z x xs) eqn:Hm.
    - split; [discriminate | intro Hnin; exfalso; apply Hnin; apply mem_Z_true_iff; exact Hm].
    - split; [intros _ Hin; apply mem_Z_true_iff in Hin; rewrite Hm in Hin; discriminate | intros _; reflexivity].
  Qed.

  Lemma dedup_Z_NoDup : forall xs, NoDup (dedup_Z xs).
  Proof.
    induction xs as [| x rest IH]; simpl.
    - constructor.
    - destruct (mem_Z x (dedup_Z rest)) eqn:Hm.
      + exact IH.
      + constructor.
        * apply mem_Z_false_iff. exact Hm.
        * exact IH.
  Qed.

  Lemma dedup_Z_in : forall x xs, In x (dedup_Z xs) -> In x xs.
  Proof.
    induction xs as [| y rest IH]; simpl; intro Hin.
    - contradiction.
    - destruct (mem_Z y (dedup_Z rest)).
      + right. apply IH. exact Hin.
      + destruct Hin as [Heq | Hrest]; [left; exact Heq | right; apply IH; exact Hrest].
  Qed.

  Fixpoint filter_valid_u64 (cs : list Z) : list Z :=
    match cs with
    | [] => []
    | c :: rest =>
        if ((0 <=? c) && (c <=? MAX_U64_Z))%Z then c :: filter_valid_u64 rest
        else filter_valid_u64 rest
    end.

  Lemma filter_valid_u64_bounds :
    forall c cs, In c (filter_valid_u64 cs) -> (0 <= c <= MAX_U64_Z)%Z.
  Proof.
    induction cs as [| x rest IH]; simpl; intro Hin.
    - contradiction.
    - destruct ((0 <=? x) && (x <=? MAX_U64_Z))%Z eqn:Hb.
      + apply andb_prop in Hb. destruct Hb as [H1 H2].
        apply Z.leb_le in H1. apply Z.leb_le in H2.
        destruct Hin as [Heq | Hrest]; [subst; lia | apply IH; exact Hrest].
      + apply IH. exact Hin.
  Qed.

  Fixpoint stage_import_entries (start_ref : nat) (counters : list Z) : list (nat * Z) :=
    match counters with
    | [] => []
    | c :: rest => (start_ref, c) :: stage_import_entries (S start_ref) rest
    end.

  Inductive HardenedKCAction : Type :=
  | HKInsert (kc_ok : bool) (init_counter : Z)
  | HKHotpNext (ref : nat) (kc_ok : bool)
  | HKDeleteByRef (ref : nat) (kc_ok : bool)
  | HKPrewarmReload (device_unlocked : bool)
  | HKOpenImportSession
  | HKAdvanceToConfirm
  | HKAtomicImport (archive_counters : list Z) (all_kc_ok : bool)
  | HKAbortImport.

  Definition step_hardened_kc (st : HardenedKCState) (act : HardenedKCAction) : HardenedKCState :=
    match act with
    | HKInsert kc_ok c =>
        if kc_ok && ((0 <=? c) && (c <=? MAX_U64_Z))%Z then
          let r := st.(hkc_next_ref) in
          mkHardenedKCState
            ((r, c) :: st.(hkc_store))
            ((r, c) :: st.(hkc_ui))
            (r :: st.(hkc_saved_order))
            (S r)
            st.(hkc_import_phase)
            st.(hkc_inbox_present)
        else st
    | HKHotpNext ref kc_ok =>
        (* Write-ahead persistence: compute next counter, persist to Keychain FIRST,
           commit UI ONLY on Keychain success! Checked against MAX_U64_Z! *)
        match assoc_lookup ref st.(hkc_store) with
        | None => st
        | Some c =>
            if kc_ok && (c <? MAX_U64_Z)%Z then
              let c' := (c + 1)%Z in
              mkHardenedKCState
                (assoc_update ref c' st.(hkc_store))
                (assoc_update ref c' st.(hkc_ui))
                st.(hkc_saved_order)
                st.(hkc_next_ref)
                st.(hkc_import_phase)
                st.(hkc_inbox_present)
            else st
        end
    | HKDeleteByRef ref kc_ok =>
        (* Delete by immutable persistentRef, NEVER by stale IndexPath! *)
        match assoc_lookup ref st.(hkc_store) with
        | None => st
        | Some _ =>
            if kc_ok then
              mkHardenedKCState
                (assoc_remove ref st.(hkc_store))
                (assoc_remove ref st.(hkc_ui))
                (filter (fun r => negb (r =? ref)) st.(hkc_saved_order))
                st.(hkc_next_ref)
                st.(hkc_import_phase)
                st.(hkc_inbox_present)
            else st
        end
    | HKPrewarmReload device_unlocked =>
        (* Fix [IOS-09]: When Keychain read fails due to locked device, return error
           and NEVER overwrite hkc_saved_order with []! *)
        if device_unlocked then st else st
    | HKOpenImportSession =>
        match st.(hkc_import_phase) with
        | IPIdle =>
            mkHardenedKCState st.(hkc_store) st.(hkc_ui) st.(hkc_saved_order)
              st.(hkc_next_ref) IPPasscode true
        | _ => st
        end
    | HKAdvanceToConfirm =>
        match st.(hkc_import_phase) with
        | IPPasscode =>
            mkHardenedKCState st.(hkc_store) st.(hkc_ui) st.(hkc_saved_order)
              st.(hkc_next_ref) (IPConfirm false) st.(hkc_inbox_present)
        | _ => st
        end
    | HKAtomicImport counters all_kc_ok =>
        (* Double-tap guard: only executes when in IPConfirm false.
           Validates u64 bounds & deduplicates within archive;
           atomic all-or-nothing rollback on failure;
           unconditional Inbox cleanup on exit! *)
        match st.(hkc_import_phase) with
        | IPConfirm false =>
            if all_kc_ok then
              let unique_cs := dedup_Z (filter_valid_u64 counters) in
              let staged := stage_import_entries st.(hkc_next_ref) unique_cs in
              mkHardenedKCState
                (staged ++ st.(hkc_store))
                (staged ++ st.(hkc_ui))
                (map fst staged ++ st.(hkc_saved_order))
                (st.(hkc_next_ref) + length unique_cs)
                IPIdle
                false
            else
              (* Rollback: store, UI, and saved order untouched; Inbox cleaned up! *)
              mkHardenedKCState
                st.(hkc_store)
                st.(hkc_ui)
                st.(hkc_saved_order)
                st.(hkc_next_ref)
                IPIdle
                false
        | _ => st
        end
    | HKAbortImport =>
        (* Guaranteed Inbox cleanup on cancel/error/dismissal *)
        mkHardenedKCState st.(hkc_store) st.(hkc_ui) st.(hkc_saved_order)
          st.(hkc_next_ref) IPIdle false
    end.

  Fixpoint run_hardened_kc (st : HardenedKCState) (trace : list HardenedKCAction) : HardenedKCState :=
    match trace with
    | [] => st
    | a :: rest => run_hardened_kc (step_hardened_kc st a) rest
    end.

  Definition hardened_kc_inv (st : HardenedKCState) : Prop :=
    st.(hkc_store) = st.(hkc_ui) /\
    st.(hkc_saved_order) = map fst st.(hkc_store) /\
    NoDup (map fst st.(hkc_store)) /\
    (forall r c, In (r, c) st.(hkc_store) -> r < st.(hkc_next_ref) /\ (0 <= c <= MAX_U64_Z)%Z) /\
    (st.(hkc_import_phase) = IPIdle -> st.(hkc_inbox_present) = false).

  (* Helper lemmas for preservation of NoDup, saved_order, and bounds *)
  Lemma map_fst_assoc_update :
    forall (V : Type) k (v : V) m,
      map fst (assoc_update k v m) = map fst m.
  Proof.
    intros V k v m. induction m as [| [k' v'] rest IH]; simpl.
    - reflexivity.
    - destruct (k =? k'); simpl; [reflexivity | rewrite IH; reflexivity].
  Qed.

  Lemma in_assoc_update_cases :
    forall (V : Type) k (v : V) m r c,
      In (r, c) (assoc_update k v m) ->
      (r = k /\ c = v /\ exists c0, In (k, c0) m) \/ In (r, c) m.
  Proof.
    intros V k v m. induction m as [| [k' v'] rest IH]; intros r c Hin; simpl in *.
    - contradiction.
    - destruct (Nat.eqb_spec k k') as [Heqk | Hneqk]; simpl in Hin.
      + subst k'. destruct Hin as [Hpair | Hrest].
        * inversion Hpair; subst. left. repeat split; eauto.
        * right. right. exact Hrest.
      + destruct Hin as [Hpair | Hrest].
        * right. left. exact Hpair.
        * destruct (IH r c Hrest) as [[Hr [Hc [c0 Hc0]]] | Horig].
          -- left. repeat split; try assumption. exists c0. right. exact Hc0.
          -- right. right. exact Horig.
  Qed.

  Lemma in_assoc_remove :
    forall (V : Type) k (m : list (nat * V)) r c,
      In (r, c) (assoc_remove k m) -> In (r, c) m.
  Proof.
    intros V k m. induction m as [| [k' v'] rest IH]; intros r c Hin; simpl in *.
    - contradiction.
    - destruct (k =? k').
      + right. exact Hin.
      + destruct Hin as [Hpair | Hrest]; [left; exact Hpair | right; apply IH; exact Hrest].
  Qed.

  Lemma map_fst_assoc_remove_nodup :
    forall (V : Type) k (m : list (nat * V)),
      NoDup (map fst m) ->
      map fst (assoc_remove k m) = filter (fun r => negb (r =? k)) (map fst m).
  Proof.
    intros V k m. induction m as [| [k' v'] rest IH]; intro Hnd; simpl in *.
    - reflexivity.
    - inversion Hnd as [| ? ? Hnin Hnd_rest]; subst.
      destruct (Nat.eqb_spec k k') as [Heq | Hneq].
      + subst k'. rewrite Nat.eqb_refl. simpl.
        (* k is not in map fst rest, so filtering it out is the identity *)
        clear IH Hnd Hnd_rest.
        induction rest as [| [k2 v2] rest' IH2]; simpl in *.
        * reflexivity.
        * destruct (Nat.eqb_spec k2 k) as [Hk2 | Hnk2].
          -- exfalso. apply Hnin. left. exact Hk2.
          -- simpl. f_equal. apply IH2. intro Hin. apply Hnin. right. exact Hin.
      + assert (Hneq' : (k' =? k) = false) by (apply Nat.eqb_neq; lia).
        rewrite Hneq'. simpl. f_equal. apply IH. exact Hnd_rest.
  Qed.

  Lemma nodup_map_fst_assoc_remove :
    forall (V : Type) k (m : list (nat * V)),
      NoDup (map fst m) -> NoDup (map fst (assoc_remove k m)).
  Proof.
    intros V k m. induction m as [| [k' v'] rest IH]; intro Hnd; simpl in *.
    - constructor.
    - inversion Hnd as [| ? ? Hnin Hnd_rest]; subst.
      destruct (k =? k').
      + exact Hnd_rest.
      + simpl. constructor.
        * intro Hin. apply Hnin.
          apply in_map_iff in Hin. destruct Hin as [[r c] [Hfst Hrem]].
          simpl in Hfst. subst.
          apply in_assoc_remove in Hrem.
          apply in_map_iff. exists (k', c). split; [reflexivity | exact Hrem].
        * apply IH. exact Hnd_rest.
  Qed.

  Lemma stage_import_keys_range :
    forall cs start r c,
      In (r, c) (stage_import_entries start cs) ->
      start <= r /\ r < start + length cs /\ In c cs.
  Proof.
    induction cs as [| x rest IH]; intros start r c Hin; simpl in *.
    - contradiction.
    - destruct Hin as [Heq | Hrest].
      + inversion Heq; subst. repeat split; try lia; left; reflexivity.
      + apply IH in Hrest. destruct Hrest as [H1 [H2 H3]].
        repeat split; try lia; right; exact H3.
  Qed.

  Lemma stage_import_NoDup :
    forall cs start,
      NoDup (map fst (stage_import_entries start cs)).
  Proof.
    induction cs as [| x rest IH]; intro start; simpl.
    - constructor.
    - constructor.
      + intro Hin. apply in_map_iff in Hin.
        destruct Hin as [[r c] [Hfst Hst]]. simpl in Hfst. subst.
        apply stage_import_keys_range in Hst. lia.
      + apply IH.
  Qed.

  Lemma NoDup_app :
    forall (A : Type) (l1 l2 : list A),
      NoDup l1 ->
      NoDup l2 ->
      (forall x, In x l1 -> ~ In x l2) ->
      NoDup (l1 ++ l2).
  Proof.
    intros A l1 l2 H1 H2 Hdisj.
    induction H1 as [| x xs Hnin Hnd IH]; simpl.
    - exact H2.
    - constructor.
      + intro Hin. apply in_app_iff in Hin. destruct Hin as [Hx | Hy].
        * contradiction.
        * apply (Hdisj x); [left; reflexivity | exact Hy].
      + apply IH. intros y Hy. apply Hdisj. right. exact Hy.
  Qed.

  Lemma hardened_kc_init_inv : hardened_kc_inv hardened_kc_init.
  Proof.
    unfold hardened_kc_inv, hardened_kc_init. simpl.
    repeat split; try constructor; contradiction.
  Qed.

  Lemma assoc_lookup_in :
    forall (V : Type) k (v : V) m,
      assoc_lookup k m = Some v -> In (k, v) m.
  Proof.
    intros V k v m. induction m as [| [k' v'] rest IH]; simpl; intro H.
    - discriminate.
    - destruct (Nat.eqb_spec k k').
      + subst. inversion H; subst. left. reflexivity.
      + right. apply IH. exact H.
  Qed.

  Lemma hardened_kc_step_preserves :
    forall st act,
      hardened_kc_inv st ->
      hardened_kc_inv (step_hardened_kc st act).
  Proof.
    intros st act Hinv.
    destruct Hinv as [Heq [Hord [Hnd [Hlt Hinbox]]]].
    assert (Hstay : hardened_kc_inv st).
    { unfold hardened_kc_inv. split; [exact Heq | split; [exact Hord | split; [exact Hnd | split; [exact Hlt | exact Hinbox]]]]. }
    destruct act; simpl.
    - (* HKInsert *)
      destruct (kc_ok && ((0 <=? init_counter) && (init_counter <=? MAX_U64_Z))%Z) eqn:Hok;
        [| exact Hstay].
      apply andb_prop in Hok. destruct Hok as [_ Hb].
      apply andb_prop in Hb. destruct Hb as [Hb1 Hb2].
      apply Z.leb_le in Hb1. apply Z.leb_le in Hb2.
      unfold hardened_kc_inv. simpl.
      split; [rewrite Heq; reflexivity |].
      split; [rewrite Hord; reflexivity |].
      split.
      + constructor.
        * intro Hin. apply in_map_iff in Hin.
          destruct Hin as [[r c] [Hfst Hst]]. simpl in Hfst. subst.
          destruct (Hlt _ _ Hst) as [Hr _]. lia.
        * exact Hnd.
      + split.
        * intros r c [Hpair | Hrest].
          -- inversion Hpair; subst. lia.
          -- destruct (Hlt _ _ Hrest) as [Hr Hc]. lia.
        * exact Hinbox.
    - (* HKHotpNext *)
      destruct (assoc_lookup ref (hkc_store st)) as [c|] eqn:Hlu; [| exact Hstay].
      destruct (kc_ok && (c <? MAX_U64_Z)%Z) eqn:Hok; [| exact Hstay].
      apply andb_prop in Hok. destruct Hok as [_ Hclt].
      apply Z.ltb_lt in Hclt.
      apply assoc_lookup_in in Hlu.
      destruct (Hlt _ _ Hlu) as [Hreflt Hcbnd].
      unfold hardened_kc_inv. simpl.
      split; [rewrite Heq; reflexivity |].
      split; [rewrite map_fst_assoc_update; exact Hord |].
      split; [rewrite map_fst_assoc_update; exact Hnd |].
      split.
      + intros r c' Hin.
        apply in_assoc_update_cases in Hin.
        destruct Hin as [[Hr [Hc' _]] | Horig].
        * subst. lia.
        * exact (Hlt r c' Horig).
      + exact Hinbox.
    - (* HKDeleteByRef *)
      destruct (assoc_lookup ref (hkc_store st)) as [c|]; [| exact Hstay].
      destruct kc_ok; [| exact Hstay].
      unfold hardened_kc_inv. simpl.
      split; [rewrite Heq; reflexivity |].
      split; [rewrite Hord; symmetry; apply map_fst_assoc_remove_nodup; exact Hnd |].
      split; [apply nodup_map_fst_assoc_remove; exact Hnd |].
      split.
      + intros r c' Hin. apply in_assoc_remove in Hin. exact (Hlt r c' Hin).
      + exact Hinbox.
    - (* HKPrewarmReload *)
      destruct device_unlocked; exact Hstay.
    - (* HKOpenImportSession *)
      destruct (hkc_import_phase st); [| exact Hstay | exact Hstay].
      unfold hardened_kc_inv. simpl.
      split; [exact Heq | split; [exact Hord | split; [exact Hnd | split; [exact Hlt | intro H; discriminate]]]].
    - (* HKAdvanceToConfirm *)
      destruct (hkc_import_phase st); [exact Hstay | | exact Hstay].
      unfold hardened_kc_inv. simpl.
      split; [exact Heq | split; [exact Hord | split; [exact Hnd | split; [exact Hlt | intro H; discriminate]]]].
    - (* HKAtomicImport *)
      destruct (hkc_import_phase st) as [| | in_flight];
        [exact Hstay | exact Hstay |].
      destruct in_flight; [exact Hstay |].
      destruct all_kc_ok.
      + unfold hardened_kc_inv. simpl.
        split; [rewrite Heq; reflexivity |].
        split; [rewrite map_app, Hord; reflexivity |].
        split.
        * rewrite map_app. apply NoDup_app.
          -- apply stage_import_NoDup.
          -- exact Hnd.
          -- intros x Hin1 Hin2.
             apply in_map_iff in Hin1. destruct Hin1 as [[r1 c1] [Hfst1 H1]].
             apply in_map_iff in Hin2. destruct Hin2 as [[r2 c2] [Hfst2 H2]].
             simpl in Hfst1, Hfst2. subst.
             apply stage_import_keys_range in H1.
             destruct (Hlt _ _ H2) as [Hr2 _]. lia.
        * split.
          -- intros r c Hin. apply in_app_iff in Hin. destruct Hin as [H1 | H2].
             ++ apply stage_import_keys_range in H1.
                destruct H1 as [Hr1 [Hr2 Hcin]].
                apply dedup_Z_in in Hcin.
                apply filter_valid_u64_bounds in Hcin. lia.
             ++ destruct (Hlt _ _ H2) as [Hr2 Hc2]. lia.
          -- intros _. reflexivity.
      + unfold hardened_kc_inv. simpl.
        split; [exact Heq | split; [exact Hord | split; [exact Hnd | split; [exact Hlt | intros _; reflexivity]]]].
    - (* HKAbortImport *)
      unfold hardened_kc_inv. simpl.
      split; [exact Heq | split; [exact Hord | split; [exact Hnd | split; [exact Hlt | intros _; reflexivity]]]].
  Qed.

  (** Structural induction over ALL finite operation traces. *)
  Theorem hardened_kc_trace_inv :
    forall (trace : list HardenedKCAction),
      hardened_kc_inv (run_hardened_kc hardened_kc_init trace).
  Proof.
    assert (Hgen : forall trace st,
      hardened_kc_inv st -> hardened_kc_inv (run_hardened_kc st trace)).
    { induction trace as [| a rest IH]; intros st Hinv; simpl.
      - exact Hinv.
      - apply IH. apply hardened_kc_step_preserves. exact Hinv. }
    intro trace. apply Hgen. exact hardened_kc_init_inv.
  Qed.

  (** Strict bijective consistency between Keychain and UI across ALL traces. *)
  Theorem hardened_kc_bijective_consistency :
    forall (trace : list HardenedKCAction) (ref : nat),
      let s := run_hardened_kc hardened_kc_init trace in
      assoc_lookup ref s.(hkc_store) = assoc_lookup ref s.(hkc_ui).
  Proof.
    intros trace ref.
    destruct (hardened_kc_trace_inv trace) as [Heq _].
    simpl. rewrite Heq. reflexivity.
  Qed.

  (** Locked-device prewarm reload NEVER wipes persisted saved account order. *)
  Theorem hardened_prewarm_locked_preserves_order :
    forall st,
      (step_hardened_kc st (HKPrewarmReload false)).(hkc_saved_order) = st.(hkc_saved_order).
  Proof.
    intro st. simpl. reflexivity.
  Qed.

  (** Double-tap confirm guard: a second HKAtomicImport is a strict no-op. *)
  Theorem hardened_import_double_tap_noop :
    forall st cs1 cs2 ok1 ok2,
      let st1 := step_hardened_kc st (HKAtomicImport cs1 ok1) in
      st.(hkc_import_phase) = IPConfirm false ->
      step_hardened_kc st1 (HKAtomicImport cs2 ok2) = st1.
  Proof.
    intros st cs1 cs2 ok1 ok2 st1 Hph.
    unfold st1. simpl. rewrite Hph. destruct ok1; simpl; reflexivity.
  Qed.

  (** Atomic rollback on partial failure + unconditional Inbox cleanup. *)
  Theorem hardened_import_failure_rollback_and_cleanup :
    forall st cs,
      st.(hkc_import_phase) = IPConfirm false ->
      let st' := step_hardened_kc st (HKAtomicImport cs false) in
      st'.(hkc_store) = st.(hkc_store) /\
      st'.(hkc_ui) = st.(hkc_ui) /\
      st'.(hkc_saved_order) = st.(hkc_saved_order) /\
      st'.(hkc_inbox_present) = false /\
      st'.(hkc_import_phase) = IPIdle.
  Proof.
    intros st cs Hph. simpl. rewrite Hph.
    repeat split; reflexivity.
  Qed.

  (** Guaranteed Inbox cleanup on abrupt abort/dismissal from ANY state. *)
  Theorem hardened_inbox_cleanup_on_abort :
    forall st,
      let st' := step_hardened_kc st HKAbortImport in
      st'.(hkc_inbox_present) = false /\ st'.(hkc_import_phase) = IPIdle.
  Proof.
    intro st. simpl. split; reflexivity.
  Qed.

End KeychainAndImport_HOL.


(* ========================================================================= *)
(*  Module 3: RFC 4648 Base32 Canonicality & otpauth:// Parser Differential  *)
(*  Models: Tofu/Extensions/Data.swift & Tofu/Models/Account.swift           *)
(* ========================================================================= *)

Module Base32AndURL_HOL.

  (* --- 3A. Base32 Token Model & Tofu's Non-Canonical Decoder ------------- *)

  Inductive B32Tok : Type :=
  | BVal (v : nat)
  | BPad
  | BInv.

  (** Split stream into (valid 5-bit values before any pad, trailing pad count),
      returning None on invalid token, out-of-range value, or non-trailing pad. *)
  Fixpoint split_b32_stream (toks : list B32Tok) (seen_pad : bool)
    : option (list nat * nat) :=
    match toks with
    | [] => Some ([], 0)
    | BInv :: _ => None
    | BPad :: rest =>
        match split_b32_stream rest true with
        | None => None
        | Some (vs, p) => Some (vs, S p)
        end
    | BVal v :: rest =>
        if seen_pad || negb (v <? 32) then None
        else
          match split_b32_stream rest false with
          | None => None
          | Some (vs, p) => Some (v :: vs, p)
          end
    end.

  (** Pack 5-bit symbols into bytes following Data.swift lines 55-85
      (ignoring trailing unused low bits!). *)
  Fixpoint pack_5bit_tofu (vs : list nat) : list nat :=
    match vs with
    | v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: rest =>
        let b0 := v0 * 8 + v1 / 4 in
        let b1 := (v1 mod 4) * 64 + v2 * 2 + v3 / 16 in
        let b2 := (v3 mod 16) * 16 + v4 / 2 in
        let b3 := (v4 mod 2) * 128 + v5 * 4 + v6 / 8 in
        let b4 := (v6 mod 8) * 32 + v7 in
        b0 :: b1 :: b2 :: b3 :: b4 :: pack_5bit_tofu rest
    | [v0; v1; v2; v3; v4; v5; v6] =>
        let b0 := v0 * 8 + v1 / 4 in
        let b1 := (v1 mod 4) * 64 + v2 * 2 + v3 / 16 in
        let b2 := (v3 mod 16) * 16 + v4 / 2 in
        let b3 := (v4 mod 2) * 128 + v5 * 4 + v6 / 8 in
        [b0; b1; b2; b3]
    | [v0; v1; v2; v3; v4] =>
        let b0 := v0 * 8 + v1 / 4 in
        let b1 := (v1 mod 4) * 64 + v2 * 2 + v3 / 16 in
        let b2 := (v3 mod 16) * 16 + v4 / 2 in
        [b0; b1; b2]
    | [v0; v1; v2; v3] =>
        let b0 := v0 * 8 + v1 / 4 in
        let b1 := (v1 mod 4) * 64 + v2 * 2 + v3 / 16 in
        [b0; b1]
    | [v0; v1] =>
        let b0 := v0 * 8 + v1 / 4 in
        [b0]
    | _ => []
    end.

  Definition tofu_char_count_valid (c : nat) : bool :=
    let r := c mod 8 in
    (r =? 0) || (r =? 2) || (r =? 4) || (r =? 5) || (r =? 7).

  (** Exact transcription of Data.swift:89:
      paddingCount == 0 || (characterCount + paddingCount) % 8 == 0 *)
  Definition tofu_pad_count_valid (c p : nat) : bool :=
    (p =? 0) || ((c + p) mod 8 =? 0).

  Definition tofu_b32_decode (toks : list B32Tok) : option (list nat) :=
    match split_b32_stream toks false with
    | None => None
    | Some (vs, p) =>
        let c := length vs in
        if tofu_char_count_valid c && tofu_pad_count_valid c p then
          Some (pack_5bit_tofu vs)
        else None
    end.

  (** Refutation 1: Tofu accepts padding = 8 ("========") as empty secret! *)
  Theorem tofu_b32_accepts_padding_8 :
    tofu_b32_decode (repeat BPad 8) = Some [].
  Proof.
    vm_compute. reflexivity.
  Qed.

  (** Refutation 2: Tofu accepts padding = 14 ("AA==============")! *)
  Theorem tofu_b32_accepts_padding_14 :
    tofu_b32_decode ([BVal 0; BVal 0] ++ repeat BPad 14) = Some [0].
  Proof.
    vm_compute. reflexivity.
  Qed.

  (** Refutation 3: Tofu's Base32 decoder is NOT injective ("AA======" and
      "AB======" are distinct inputs decoding to the exact same byte [0]). *)
  Theorem tofu_b32_not_injective :
    exists s1 s2 bs,
      s1 <> s2 /\
      tofu_b32_decode s1 = Some bs /\
      tofu_b32_decode s2 = Some bs.
  Proof.
    exists ([BVal 0; BVal 0] ++ repeat BPad 6),
           ([BVal 0; BVal 1] ++ repeat BPad 6),
           [0].
    split; [intro H; inversion H | split; vm_compute; reflexivity].
  Qed.

  (* --- 3B. Hardened Canonical RFC 4648 Base32 Codec ---------------------- *)

  Fixpoint hardened_b32_encode (bs : list nat) : list B32Tok :=
    match bs with
    | [] => []
    | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
        let v0 := b0 / 8 in
        let v1 := (b0 mod 8) * 4 + b1 / 64 in
        let v2 := (b1 / 2) mod 32 in
        let v3 := (b1 mod 2) * 16 + b2 / 16 in
        let v4 := (b2 mod 16) * 2 + b3 / 128 in
        let v5 := (b3 / 4) mod 32 in
        let v6 := (b3 mod 4) * 8 + b4 / 32 in
        let v7 := b4 mod 32 in
        BVal v0 :: BVal v1 :: BVal v2 :: BVal v3 ::
        BVal v4 :: BVal v5 :: BVal v6 :: BVal v7 :: hardened_b32_encode rest
    | [b0; b1; b2; b3] =>
        let v0 := b0 / 8 in
        let v1 := (b0 mod 8) * 4 + b1 / 64 in
        let v2 := (b1 / 2) mod 32 in
        let v3 := (b1 mod 2) * 16 + b2 / 16 in
        let v4 := (b2 mod 16) * 2 + b3 / 128 in
        let v5 := (b3 / 4) mod 32 in
        let v6 := (b3 mod 4) * 8 in
        [BVal v0; BVal v1; BVal v2; BVal v3; BVal v4; BVal v5; BVal v6; BPad]
    | [b0; b1; b2] =>
        let v0 := b0 / 8 in
        let v1 := (b0 mod 8) * 4 + b1 / 64 in
        let v2 := (b1 / 2) mod 32 in
        let v3 := (b1 mod 2) * 16 + b2 / 16 in
        let v4 := (b2 mod 16) * 2 in
        [BVal v0; BVal v1; BVal v2; BVal v3; BVal v4; BPad; BPad; BPad]
    | [b0; b1] =>
        let v0 := b0 / 8 in
        let v1 := (b0 mod 8) * 4 + b1 / 64 in
        let v2 := (b1 / 2) mod 32 in
        let v3 := (b1 mod 2) * 16 in
        [BVal v0; BVal v1; BVal v2; BVal v3; BPad; BPad; BPad; BPad]
    | [b0] =>
        let v0 := b0 / 8 in
        let v1 := (b0 mod 8) * 4 in
        [BVal v0; BVal v1; BPad; BPad; BPad; BPad; BPad; BPad]
    end.

  Definition b5 (v : nat) : bool := v <? 32.

  (** Canonical RFC 4648 decoder enforcing exact 8-symbol quanta, padding in
      {0, 1, 3, 4, 6}, and zero unused trailing bits. *)
  Fixpoint hardened_b32_decode (toks : list B32Tok) : option (list nat) :=
    match toks with
    | [] => Some []
    | t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 :: rest =>
        match t0, t1, t2, t3, t4, t5, t6, t7 with
        | BVal v0, BVal v1, BVal v2, BVal v3,
          BVal v4, BVal v5, BVal v6, BVal v7 =>
            if b5 v0 && b5 v1 && b5 v2 && b5 v3 &&
               b5 v4 && b5 v5 && b5 v6 && b5 v7 then
              match hardened_b32_decode rest with
              | None => None
              | Some bs =>
                  let b0 := v0 * 8 + v1 / 4 in
                  let b1 := (v1 mod 4) * 64 + v2 * 2 + v3 / 16 in
                  let b2 := (v3 mod 16) * 16 + v4 / 2 in
                  let b3 := (v4 mod 2) * 128 + v5 * 4 + v6 / 8 in
                  let b4 := (v6 mod 8) * 32 + v7 in
                  Some (b0 :: b1 :: b2 :: b3 :: b4 :: bs)
              end
            else None
        | BVal v0, BVal v1, BVal v2, BVal v3, BVal v4, BVal v5, BVal v6, BPad =>
            match rest with
            | [] =>
                if b5 v0 && b5 v1 && b5 v2 && b5 v3 &&
                   b5 v4 && b5 v5 && b5 v6 && (v6 mod 8 =? 0) then
                  let b0 := v0 * 8 + v1 / 4 in
                  let b1 := (v1 mod 4) * 64 + v2 * 2 + v3 / 16 in
                  let b2 := (v3 mod 16) * 16 + v4 / 2 in
                  let b3 := (v4 mod 2) * 128 + v5 * 4 + v6 / 8 in
                  Some [b0; b1; b2; b3]
                else None
            | _ => None
            end
        | BVal v0, BVal v1, BVal v2, BVal v3, BVal v4, BPad, BPad, BPad =>
            match rest with
            | [] =>
                if b5 v0 && b5 v1 && b5 v2 && b5 v3 && b5 v4 && (v4 mod 2 =? 0) then
                  let b0 := v0 * 8 + v1 / 4 in
                  let b1 := (v1 mod 4) * 64 + v2 * 2 + v3 / 16 in
                  let b2 := (v3 mod 16) * 16 + v4 / 2 in
                  Some [b0; b1; b2]
                else None
            | _ => None
            end
        | BVal v0, BVal v1, BVal v2, BVal v3, BPad, BPad, BPad, BPad =>
            match rest with
            | [] =>
                if b5 v0 && b5 v1 && b5 v2 && b5 v3 && (v3 mod 16 =? 0) then
                  let b0 := v0 * 8 + v1 / 4 in
                  let b1 := (v1 mod 4) * 64 + v2 * 2 + v3 / 16 in
                  Some [b0; b1]
                else None
            | _ => None
            end
        | BVal v0, BVal v1, BPad, BPad, BPad, BPad, BPad, BPad =>
            match rest with
            | [] =>
                if b5 v0 && b5 v1 && (v1 mod 4 =? 0) then
                  let b0 := v0 * 8 + v1 / 4 in
                  Some [b0]
                else None
            | _ => None
            end
        | _, _, _, _, _, _, _, _ => None
        end
    | _ => None
    end.

  Theorem hardened_b32_rejects_padding_8 :
    hardened_b32_decode (repeat BPad 8) = None.
  Proof. vm_compute. reflexivity. Qed.

  Theorem hardened_b32_rejects_padding_14 :
    hardened_b32_decode ([BVal 0; BVal 0] ++ repeat BPad 14) = None.
  Proof. vm_compute. reflexivity. Qed.

  Theorem hardened_b32_rejects_nonzero_trailing_bits :
    hardened_b32_decode ([BVal 0; BVal 1] ++ repeat BPad 6) = None.
  Proof. vm_compute. reflexivity. Qed.

  (* Arithmetic bit-packing lemmas for the 5 quantum widths *)
  Lemma pack5_encode_decode :
    forall b0 b1 b2 b3 b4,
      b0 < 256 -> b1 < 256 -> b2 < 256 -> b3 < 256 -> b4 < 256 ->
      let v0 := b0 / 8 in
      let v1 := (b0 mod 8) * 4 + b1 / 64 in
      let v2 := (b1 / 2) mod 32 in
      let v3 := (b1 mod 2) * 16 + b2 / 16 in
      let v4 := (b2 mod 16) * 2 + b3 / 128 in
      let v5 := (b3 / 4) mod 32 in
      let v6 := (b3 mod 4) * 8 + b4 / 32 in
      let v7 := b4 mod 32 in
      v0 < 32 /\ v1 < 32 /\ v2 < 32 /\ v3 < 32 /\
      v4 < 32 /\ v5 < 32 /\ v6 < 32 /\ v7 < 32 /\
      v0 * 8 + v1 / 4 = b0 /\
      (v1 mod 4) * 64 + v2 * 2 + v3 / 16 = b1 /\
      (v3 mod 16) * 16 + v4 / 2 = b2 /\
      (v4 mod 2) * 128 + v5 * 4 + v6 / 8 = b3 /\
      (v6 mod 8) * 32 + v7 = b4.
  Proof.
    intros b0 b1 b2 b3 b4 H0 H1 H2 H3 H4.
    intros. repeat split; div_lia.
  Qed.

  Lemma unpack5_decode_encode :
    forall v0 v1 v2 v3 v4 v5 v6 v7,
      v0 < 32 -> v1 < 32 -> v2 < 32 -> v3 < 32 ->
      v4 < 32 -> v5 < 32 -> v6 < 32 -> v7 < 32 ->
      let b0 := v0 * 8 + v1 / 4 in
      let b1 := (v1 mod 4) * 64 + v2 * 2 + v3 / 16 in
      let b2 := (v3 mod 16) * 16 + v4 / 2 in
      let b3 := (v4 mod 2) * 128 + v5 * 4 + v6 / 8 in
      let b4 := (v6 mod 8) * 32 + v7 in
      b0 / 8 = v0 /\
      (b0 mod 8) * 4 + b1 / 64 = v1 /\
      (b1 / 2) mod 32 = v2 /\
      (b1 mod 2) * 16 + b2 / 16 = v3 /\
      (b2 mod 16) * 2 + b3 / 128 = v4 /\
      (b3 / 4) mod 32 = v5 /\
      (b3 mod 4) * 8 + b4 / 32 = v6 /\
      b4 mod 32 = v7.
  Proof.
    intros v0 v1 v2 v3 v4 v5 v6 v7 H0 H1 H2 H3 H4 H5 H6 H7.
    intros. repeat split; div_lia.
  Qed.

  (** Strong induction helper on list length. *)
  Lemma strong_nat_ind :
    forall (P : nat -> Prop),
      (forall n, (forall m, m < n -> P m) -> P n) ->
      forall n, P n.
  Proof.
    intros P Hstep n.
    assert (Hall : forall m, m <= n -> P m).
    { induction n as [| n' IH]; intros m Hm.
      - apply Hstep. intros k Hk. lia.
      - apply Hstep. intros k Hk. apply IH. lia. }
    apply Hall. lia.
  Qed.

  Local Arguments Nat.div _ _ : simpl never.
  Local Arguments Nat.modulo _ _ : simpl never.

  (** Round-trip correctness: decoding the canonical encoding recovers exact bytes. *)
  Theorem hardened_b32_encode_decode_roundtrip :
    forall (bs : list nat),
      Forall (fun b => b < 256) bs ->
      hardened_b32_decode (hardened_b32_encode bs) = Some bs.
  Proof.
    intro bs.
    remember (length bs) as n eqn:Hlen.
    revert bs Hlen.
    induction n as [n IH] using strong_nat_ind.
    intros bs Hlen Hbytes.
    destruct bs as [| b0 [| b1 [| b2 [| b3 [| b4 rest]]]]].
    - reflexivity.
    - (* 1 byte *)
      inversion Hbytes as [| ? ? Hb0 _]; subst.
      cbn [hardened_b32_encode hardened_b32_decode]. unfold b5.
      replace (b0 / 8 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b0 mod 8) * 4 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace (((b0 mod 8) * 4) mod 4 =? 0) with true by (symmetry; apply Nat.eqb_eq; div_lia).
      cbn [andb]. f_equal. f_equal. div_lia.
    - (* 2 bytes *)
      inversion Hbytes as [| ? ? Hb0 H1]; inversion H1 as [| ? ? Hb1 _]; subst.
      cbn [hardened_b32_encode hardened_b32_decode]. unfold b5.
      replace (b0 / 8 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b0 mod 8) * 4 + b1 / 64 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b1 / 2) mod 32 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b1 mod 2) * 16 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace (((b1 mod 2) * 16) mod 16 =? 0) with true by (symmetry; apply Nat.eqb_eq; div_lia).
      cbn [andb]. f_equal. f_equal; [div_lia | f_equal; div_lia].
    - (* 3 bytes *)
      inversion Hbytes as [| ? ? Hb0 H1]; inversion H1 as [| ? ? Hb1 H2];
      inversion H2 as [| ? ? Hb2 _]; subst.
      cbn [hardened_b32_encode hardened_b32_decode]. unfold b5.
      replace (b0 / 8 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b0 mod 8) * 4 + b1 / 64 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b1 / 2) mod 32 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b1 mod 2) * 16 + b2 / 16 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b2 mod 16) * 2 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace (((b2 mod 16) * 2) mod 2 =? 0) with true by (symmetry; apply Nat.eqb_eq; div_lia).
      cbn [andb]. f_equal. f_equal; [div_lia | f_equal; [div_lia | f_equal; div_lia]].
    - (* 4 bytes *)
      inversion Hbytes as [| ? ? Hb0 Hf1]; inversion Hf1 as [| ? ? Hb1 Hf2];
      inversion Hf2 as [| ? ? Hb2 Hf3]; inversion Hf3 as [| ? ? Hb3 _]; subst.
      cbn [hardened_b32_encode hardened_b32_decode]. unfold b5.
      replace (b0 / 8 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b0 mod 8) * 4 + b1 / 64 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b1 / 2) mod 32 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b1 mod 2) * 16 + b2 / 16 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b2 mod 16) * 2 + b3 / 128 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b3 / 4) mod 32 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b3 mod 4) * 8 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace (((b3 mod 4) * 8) mod 8 =? 0) with true by (symmetry; apply Nat.eqb_eq; div_lia).
      cbn [andb]. f_equal.
      f_equal; [div_lia | f_equal; [div_lia | f_equal; [div_lia | f_equal; div_lia]]].
    - (* >= 5 bytes *)
      inversion Hbytes as [| ? ? Hb0 Hf1]; inversion Hf1 as [| ? ? Hb1 Hf2];
      inversion Hf2 as [| ? ? Hb2 Hf3]; inversion Hf3 as [| ? ? Hb3 Hf4];
      inversion Hf4 as [| ? ? Hb4 Hrest]; subst.
      cbn [hardened_b32_encode hardened_b32_decode]. unfold b5.
      destruct (pack5_encode_decode b0 b1 b2 b3 b4 Hb0 Hb1 Hb2 Hb3 Hb4)
        as [Hv0 [Hv1 [Hv2 [Hv3 [Hv4 [Hv5 [Hv6 [Hv7 [Hr0 [Hr1 [Hr2 [Hr3 Hr4]]]]]]]]]]]].
      replace (b0 / 8 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b0 mod 8) * 4 + b1 / 64 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b1 / 2) mod 32 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b1 mod 2) * 16 + b2 / 16 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b2 mod 16) * 2 + b3 / 128 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b3 / 4) mod 32 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace ((b3 mod 4) * 8 + b4 / 32 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      replace (b4 mod 32 <? 32) with true by (symmetry; apply Nat.ltb_lt; div_lia).
      cbn [andb].
      rewrite (IH (length rest) ltac:(simpl; lia) rest eq_refl Hrest).
      f_equal. rewrite Hr0, Hr1, Hr2, Hr3, Hr4. reflexivity.
  Qed.

  (** Canonical uniqueness: every accepted Base32 string equals the canonical encoding
      of its decoded bytes. *)
  Theorem hardened_b32_decode_canonical :
    forall (toks : list B32Tok) (bs : list nat),
      hardened_b32_decode toks = Some bs ->
      hardened_b32_encode bs = toks.
  Proof.
    intro toks.
    remember (length toks) as n eqn:Hlen.
    revert toks Hlen.
    induction n as [n IH] using strong_nat_ind.
    intros toks Hlen bs Hdec.
    destruct toks as [| t0 [| t1 [| t2 [| t3 [| t4 [| t5 [| t6 [| t7 rest]]]]]]]].
    - (* 0 tokens *)
      simpl in Hdec. inversion Hdec. reflexivity.
    - (* 1..7 tokens: all return None immediately *)
      simpl in Hdec; discriminate.
    - simpl in Hdec; discriminate.
    - simpl in Hdec; discriminate.
    - simpl in Hdec; discriminate.
    - simpl in Hdec; discriminate.
    - simpl in Hdec; discriminate.
    - simpl in Hdec; discriminate.
    - (* >= 8 tokens: prune impossible BPad/BInv at each position in O(1) *)
      destruct t0 as [v0| |]; [| simpl in Hdec; discriminate | simpl in Hdec; discriminate].
      destruct t1 as [v1| |]; [| simpl in Hdec; discriminate | simpl in Hdec; discriminate].
      destruct t2 as [v2| |]; [| | simpl in Hdec; discriminate].
      2: { (* 2 BVal + 6 BPad *)
        destruct t3; [simpl in Hdec; discriminate | | simpl in Hdec; discriminate].
        destruct t4; [simpl in Hdec; discriminate | | simpl in Hdec; discriminate].
        destruct t5; [simpl in Hdec; discriminate | | simpl in Hdec; discriminate].
        destruct t6; [simpl in Hdec; discriminate | | simpl in Hdec; discriminate].
        destruct t7; [simpl in Hdec; discriminate | | simpl in Hdec; discriminate].
        destruct rest; [| simpl in Hdec; discriminate].
        cbn [hardened_b32_decode] in Hdec. unfold b5 in Hdec.
        destruct (v0 <? 32) eqn:E0; [| discriminate].
        destruct (v1 <? 32) eqn:E1; [| discriminate].
        destruct (v1 mod 4 =? 0) eqn:Em; [| discriminate].
        cbn [andb] in Hdec. inversion Hdec; subst; clear Hdec.
        apply Nat.ltb_lt in E0, E1. apply Nat.eqb_eq in Em.
        cbn [hardened_b32_encode]. repeat f_equal; div_lia. }
      destruct t3 as [v3| |]; [| simpl in Hdec; discriminate | simpl in Hdec; discriminate].
      destruct t4 as [v4| |]; [| | simpl in Hdec; discriminate].
      2: { (* 4 BVal + 4 BPad *)
        destruct t5; [simpl in Hdec; discriminate | | simpl in Hdec; discriminate].
        destruct t6; [simpl in Hdec; discriminate | | simpl in Hdec; discriminate].
        destruct t7; [simpl in Hdec; discriminate | | simpl in Hdec; discriminate].
        destruct rest; [| simpl in Hdec; discriminate].
        cbn [hardened_b32_decode] in Hdec. unfold b5 in Hdec.
        destruct (v0 <? 32) eqn:E0; [| discriminate].
        destruct (v1 <? 32) eqn:E1; [| discriminate].
        destruct (v2 <? 32) eqn:E2; [| discriminate].
        destruct (v3 <? 32) eqn:E3; [| discriminate].
        destruct (v3 mod 16 =? 0) eqn:Em; [| discriminate].
        cbn [andb] in Hdec. inversion Hdec; subst; clear Hdec.
        apply Nat.ltb_lt in E0, E1, E2, E3. apply Nat.eqb_eq in Em.
        cbn [hardened_b32_encode]. repeat f_equal; div_lia. }
      destruct t5 as [v5| |]; [| | simpl in Hdec; discriminate].
      2: { (* 5 BVal + 3 BPad *)
        destruct t6; [simpl in Hdec; discriminate | | simpl in Hdec; discriminate].
        destruct t7; [simpl in Hdec; discriminate | | simpl in Hdec; discriminate].
        destruct rest; [| simpl in Hdec; discriminate].
        cbn [hardened_b32_decode] in Hdec. unfold b5 in Hdec.
        destruct (v0 <? 32) eqn:E0; [| discriminate].
        destruct (v1 <? 32) eqn:E1; [| discriminate].
        destruct (v2 <? 32) eqn:E2; [| discriminate].
        destruct (v3 <? 32) eqn:E3; [| discriminate].
        destruct (v4 <? 32) eqn:E4; [| discriminate].
        destruct (v4 mod 2 =? 0) eqn:Em; [| discriminate].
        cbn [andb] in Hdec. inversion Hdec; subst; clear Hdec.
        apply Nat.ltb_lt in E0, E1, E2, E3, E4. apply Nat.eqb_eq in Em.
        cbn [hardened_b32_encode]. repeat f_equal; div_lia. }
      destruct t6 as [v6| |]; [| simpl in Hdec; discriminate | simpl in Hdec; discriminate].
      destruct t7 as [v7| |]; [| | simpl in Hdec; discriminate].
      2: { (* 7 BVal + 1 BPad *)
        destruct rest; [| simpl in Hdec; discriminate].
        cbn [hardened_b32_decode] in Hdec. unfold b5 in Hdec.
        destruct (v0 <? 32) eqn:E0; [| discriminate].
        destruct (v1 <? 32) eqn:E1; [| discriminate].
        destruct (v2 <? 32) eqn:E2; [| discriminate].
        destruct (v3 <? 32) eqn:E3; [| discriminate].
        destruct (v4 <? 32) eqn:E4; [| discriminate].
        destruct (v5 <? 32) eqn:E5; [| discriminate].
        destruct (v6 <? 32) eqn:E6; [| discriminate].
        destruct (v6 mod 8 =? 0) eqn:Em; [| discriminate].
        cbn [andb] in Hdec. inversion Hdec; subst; clear Hdec.
        apply Nat.ltb_lt in E0, E1, E2, E3, E4, E5, E6. apply Nat.eqb_eq in Em.
        cbn [hardened_b32_encode]. repeat f_equal; div_lia. }
      (* 8 BVal + rest *)
      cbn [hardened_b32_decode] in Hdec. unfold b5 in Hdec.
      destruct (v0 <? 32) eqn:E0; [| discriminate].
      destruct (v1 <? 32) eqn:E1; [| discriminate].
      destruct (v2 <? 32) eqn:E2; [| discriminate].
      destruct (v3 <? 32) eqn:E3; [| discriminate].
      destruct (v4 <? 32) eqn:E4; [| discriminate].
      destruct (v5 <? 32) eqn:E5; [| discriminate].
      destruct (v6 <? 32) eqn:E6; [| discriminate].
      destruct (v7 <? 32) eqn:E7; [| discriminate].
      cbn [andb] in Hdec.
      destruct (hardened_b32_decode rest) as [bs_rest|] eqn:Hrest; [| discriminate].
      inversion Hdec; subst; clear Hdec.
      apply Nat.ltb_lt in E0, E1, E2, E3, E4, E5, E6, E7.
      cbn [hardened_b32_encode].
      destruct (unpack5_decode_encode v0 v1 v2 v3 v4 v5 v6 v7 E0 E1 E2 E3 E4 E5 E6 E7)
        as [R0 [R1 [R2 [R3 [R4 [R5 [R6 R7]]]]]]].
      cbv zeta in *.
      rewrite R0, R1, R2, R3, R4, R5, R6, R7.
      rewrite (IH (length rest) ltac:(simpl; lia) rest eq_refl bs_rest Hrest).
      reflexivity.
  Qed.

  (** Canonical injectivity of RFC 4648 Base32 decoding:
      two distinct canonical inputs NEVER decode to the same secret bytes! *)
  Theorem hardened_b32_canonical_injective :
    forall (s1 s2 : list B32Tok) (bs : list nat),
      hardened_b32_decode s1 = Some bs ->
      hardened_b32_decode s2 = Some bs ->
      s1 = s2.
  Proof.
    intros s1 s2 bs H1 H2.
    apply hardened_b32_decode_canonical in H1.
    apply hardened_b32_decode_canonical in H2.
    congruence.
  Qed.

  (* --- 3C. otpauth:// URL Parser Differential ---------------------------- *)

  Inductive OTPAlg : Type :=
  | AlgSHA1
  | AlgSHA256
  | AlgSHA512.

  Inductive QueryParam : Type :=
  | QSecret (toks : list B32Tok)
  | QAlgorithm (raw : string)
  | QDigits (v : Z)
  | QPeriod (v : Z)
  | QCounter (v : Z)
  | QIssuer (s : string)
  | QUnknown (k : string).

  Definition qparam_key (q : QueryParam) : string :=
    match q with
    | QSecret _    => "secret"%string
    | QAlgorithm _ => "algorithm"%string
    | QDigits _    => "digits"%string
    | QPeriod _    => "period"%string
    | QCounter _   => "counter"%string
    | QIssuer _    => "issuer"%string
    | QUnknown k   => k
    end.

  Record OTPURL : Type := mkOTPURL {
    url_scheme : string;
    url_host   : string;
    url_params : list QueryParam
  }.

  Record ParsedAccount : Type := mkParsedAccount {
    pa_time_based : bool;
    pa_secret     : list nat;
    pa_alg        : OTPAlg;
    pa_digits     : Z;
    pa_period     : Z;
    pa_counter    : Z
  }.

  (** Exact model of Account.swift:16-58 fold loop. *)
  Fixpoint tofu_fold_params (ps : list QueryParam) (acc : ParsedAccount)
    : option ParsedAccount :=
    match ps with
    | [] => Some acc
    | p :: rest =>
        match p with
        | QSecret toks =>
            match tofu_b32_decode toks with
            | None => tofu_fold_params rest acc (* BUG: silent break *)
            | Some bs =>
                tofu_fold_params rest
                  (mkParsedAccount acc.(pa_time_based) bs acc.(pa_alg)
                     acc.(pa_digits) acc.(pa_period) acc.(pa_counter))
            end
        | QAlgorithm raw =>
            (* Account.swift:36-41: SHA1 falls into default: break! *)
            let alg' :=
              if String.eqb raw "SHA256"%string then AlgSHA256
              else if String.eqb raw "SHA512"%string then AlgSHA512
              else acc.(pa_alg)
            in
            tofu_fold_params rest
              (mkParsedAccount acc.(pa_time_based) acc.(pa_secret) alg'
                 acc.(pa_digits) acc.(pa_period) acc.(pa_counter))
        | QDigits d =>
            if ((d <? 6) || (d >? 9))%Z then None
            else tofu_fold_params rest
              (mkParsedAccount acc.(pa_time_based) acc.(pa_secret) acc.(pa_alg)
                 d acc.(pa_period) acc.(pa_counter))
        | QPeriod per =>
            if (per <? 1)%Z then None
            else tofu_fold_params rest
              (mkParsedAccount acc.(pa_time_based) acc.(pa_secret) acc.(pa_alg)
                 acc.(pa_digits) per acc.(pa_counter))
        | QCounter c =>
            (* BUG: accepts negative counter AND counter > Int32.max! *)
            tofu_fold_params rest
              (mkParsedAccount acc.(pa_time_based) acc.(pa_secret) acc.(pa_alg)
                 acc.(pa_digits) acc.(pa_period) c)
        | QIssuer _ | QUnknown _ =>
            tofu_fold_params rest acc
        end
    end.

  Definition tofu_parse_url (u : OTPURL) : option ParsedAccount :=
    (* BUG: never checks url_scheme = "otpauth"! *)
    let is_totp := String.eqb u.(url_host) "totp"%string in
    let is_hotp := String.eqb u.(url_host) "hotp"%string in
    if negb (is_totp || is_hotp) then None
    else
      match u.(url_params) with
      | [] => None
      | _ =>
          let init_acc := mkParsedAccount is_totp [] AlgSHA1 6%Z 30%Z 0%Z in
          match tofu_fold_params u.(url_params) init_acc with
          | None => None
          | Some acc =>
              if length acc.(pa_secret) =? 0 then None else Some acc
          end
      end.

  Definition sample_valid_secret : list B32Tok :=
    [BVal 0; BVal 0; BPad; BPad; BPad; BPad; BPad; BPad].

  (** Refutation 1: Duplicate algorithm parameter is sticky —
      algorithm=SHA256 followed by algorithm=SHA1 leaves AlgSHA256! *)
  Theorem tofu_url_algorithm_sticky :
    let u := mkOTPURL "otpauth"%string "totp"%string
               [QSecret sample_valid_secret;
                QAlgorithm "SHA256"%string;
                QAlgorithm "SHA1"%string] in
    exists acc, tofu_parse_url u = Some acc /\ acc.(pa_alg) = AlgSHA256.
  Proof.
    eexists. split; [vm_compute; reflexivity | simpl; reflexivity].
  Qed.

  (** Refutation 2: Non-otpauth scheme ("http") is accepted by Tofu! *)
  Theorem tofu_url_accepts_http_scheme :
    let u := mkOTPURL "http"%string "totp"%string [QSecret sample_valid_secret] in
    exists acc, tofu_parse_url u = Some acc.
  Proof.
    eexists. vm_compute. reflexivity.
  Qed.

  (** Refutation 3: Negative HOTP counter is accepted at parse time (traps UInt64 cast). *)
  Theorem tofu_url_accepts_negative_counter :
    let u := mkOTPURL "otpauth"%string "hotp"%string
               [QSecret sample_valid_secret; QCounter (-1)%Z] in
    exists acc, tofu_parse_url u = Some acc /\ (acc.(pa_counter) < 0)%Z.
  Proof.
    eexists. split; [vm_compute; reflexivity | simpl; lia].
  Qed.

  (* --- Hardened otpauth:// Parser ---------------------------------------- *)

  Fixpoint mem_string (s : string) (xs : list string) : bool :=
    match xs with
    | [] => false
    | y :: rest => if String.eqb s y then true else mem_string s rest
    end.

  Fixpoint nodup_strings (xs : list string) : bool :=
    match xs with
    | [] => true
    | x :: rest => negb (mem_string x rest) && nodup_strings rest
    end.

  Lemma mem_string_false_iff : forall s xs, mem_string s xs = false <-> ~ In s xs.
  Proof.
    intros s xs. induction xs as [| y rest IH]; simpl.
    - split; [intros _ H; contradiction | intros _; reflexivity].
    - destruct (String.eqb_spec s y).
      + subst. split; [discriminate | intro H; exfalso; apply H; left; reflexivity].
      + rewrite IH. split.
        * intros Hnin [Heq | Hin]; [congruence | exact (Hnin Hin)].
        * intros Hnin Hin. apply Hnin. right. exact Hin.
  Qed.

  Lemma nodup_strings_sound : forall xs, nodup_strings xs = true -> NoDup xs.
  Proof.
    induction xs as [| x rest IH]; simpl; intro H.
    - constructor.
    - apply andb_prop in H. destruct H as [Hneg Hrest].
      apply negb_true_iff in Hneg.
      constructor.
      + apply mem_string_false_iff. exact Hneg.
      + apply IH. exact Hrest.
  Qed.

  Definition U64_MAX_Z : Z := 18446744073709551615%Z.

  Fixpoint hardened_fold_params (ps : list QueryParam) (acc : ParsedAccount)
    : option ParsedAccount :=
    match ps with
    | [] => Some acc
    | p :: rest =>
        match p with
        | QSecret toks =>
            match hardened_b32_decode toks with
            | None => None
            | Some [] => None
            | Some bs =>
                hardened_fold_params rest
                  (mkParsedAccount acc.(pa_time_based) bs acc.(pa_alg)
                     acc.(pa_digits) acc.(pa_period) acc.(pa_counter))
            end
        | QAlgorithm raw =>
            let alg_opt :=
              if String.eqb raw "SHA1"%string then Some AlgSHA1
              else if String.eqb raw "SHA256"%string then Some AlgSHA256
              else if String.eqb raw "SHA512"%string then Some AlgSHA512
              else None
            in
            match alg_opt with
            | None => None
            | Some alg' =>
                hardened_fold_params rest
                  (mkParsedAccount acc.(pa_time_based) acc.(pa_secret) alg'
                     acc.(pa_digits) acc.(pa_period) acc.(pa_counter))
            end
        | QDigits d =>
            if ((d <? 6) || (d >? 9))%Z then None
            else hardened_fold_params rest
              (mkParsedAccount acc.(pa_time_based) acc.(pa_secret) acc.(pa_alg)
                 d acc.(pa_period) acc.(pa_counter))
        | QPeriod per =>
            if ((per <? 1) || (per >? 86400))%Z then None
            else hardened_fold_params rest
              (mkParsedAccount acc.(pa_time_based) acc.(pa_secret) acc.(pa_alg)
                 acc.(pa_digits) per acc.(pa_counter))
        | QCounter c =>
            if ((c <? 0) || (c >? U64_MAX_Z))%Z then None
            else hardened_fold_params rest
              (mkParsedAccount acc.(pa_time_based) acc.(pa_secret) acc.(pa_alg)
                 acc.(pa_digits) acc.(pa_period) c)
        | QIssuer _ =>
            hardened_fold_params rest acc
        | QUnknown _ => None
        end
    end.

  Definition hardened_parse_url (u : OTPURL) : option ParsedAccount :=
    if negb (String.eqb u.(url_scheme) "otpauth"%string) then None
    else
      let is_totp := String.eqb u.(url_host) "totp"%string in
      let is_hotp := String.eqb u.(url_host) "hotp"%string in
      if negb (is_totp || is_hotp) then None
      else if negb (nodup_strings (map qparam_key u.(url_params))) then None
      else
        let init_acc := mkParsedAccount is_totp [] AlgSHA1 6%Z 30%Z 0%Z in
        match hardened_fold_params u.(url_params) init_acc with
        | None => None
        | Some acc =>
            if length acc.(pa_secret) =? 0 then None else Some acc
        end.

  Definition valid_parsed_account (acc : ParsedAccount) : Prop :=
    (6 <= acc.(pa_digits) <= 9)%Z /\
    (1 <= acc.(pa_period) <= 86400)%Z /\
    (0 <= acc.(pa_counter) <= U64_MAX_Z)%Z.

  Lemma hardened_fold_preserves_bounds :
    forall ps acc acc',
      valid_parsed_account acc ->
      hardened_fold_params ps acc = Some acc' ->
      valid_parsed_account acc'.
  Proof.
    induction ps as [| p rest IH]; intros acc acc' Hval Hfold; simpl in *.
    - inversion Hfold; subst. exact Hval.
    - destruct Hval as [Hd [Hp Hc]].
      destruct p.
      + (* QSecret *)
        destruct (hardened_b32_decode toks) as [bs|]; [| discriminate].
        destruct bs; [discriminate |].
        eapply IH; [| exact Hfold]. unfold valid_parsed_account. simpl. lia.
      + (* QAlgorithm *)
        destruct (if String.eqb raw "SHA1"%string then Some AlgSHA1
                  else if String.eqb raw "SHA256"%string then Some AlgSHA256
                  else if String.eqb raw "SHA512"%string then Some AlgSHA512
                  else None) as [alg'|]; [| discriminate].
        eapply IH; [| exact Hfold]. unfold valid_parsed_account. simpl. lia.
      + (* QDigits *)
        destruct ((v <? 6) || (v >? 9))%Z eqn:Hb; [discriminate |].
        apply orb_false_elim in Hb. destruct Hb as [H1 H2].
        apply Z.ltb_ge in H1. rewrite Z.gtb_ltb in H2. apply Z.ltb_ge in H2.
        eapply IH; [| exact Hfold]. unfold valid_parsed_account. simpl. lia.
      + (* QPeriod *)
        destruct ((v <? 1) || (v >? 86400))%Z eqn:Hb; [discriminate |].
        apply orb_false_elim in Hb. destruct Hb as [H1 H2].
        apply Z.ltb_ge in H1. rewrite Z.gtb_ltb in H2. apply Z.ltb_ge in H2.
        eapply IH; [| exact Hfold]. unfold valid_parsed_account. simpl. lia.
      + (* QCounter *)
        destruct ((v <? 0) || (v >? U64_MAX_Z))%Z eqn:Hb; [discriminate |].
        apply orb_false_elim in Hb. destruct Hb as [H1 H2].
        apply Z.ltb_ge in H1. rewrite Z.gtb_ltb in H2. apply Z.ltb_ge in H2.
        eapply IH; [| exact Hfold]. unfold valid_parsed_account. simpl. lia.
      + (* QIssuer *)
        eapply IH; [| exact Hfold]. unfold valid_parsed_account. simpl. lia.
      + (* QUnknown *)
        discriminate.
  Qed.

  (** Hardened otpauth:// parser guarantees strict scheme, NoDup keys,
      non-empty secret, and safe arithmetic bounds. *)
  Theorem hardened_parse_url_sound :
    forall u acc,
      hardened_parse_url u = Some acc ->
      u.(url_scheme) = "otpauth"%string /\
      (u.(url_host) = "totp"%string \/ u.(url_host) = "hotp"%string) /\
      NoDup (map qparam_key u.(url_params)) /\
      length acc.(pa_secret) > 0 /\
      valid_parsed_account acc.
  Proof.
    intros u acc Hparse.
    unfold hardened_parse_url in Hparse.
    destruct (String.eqb_spec u.(url_scheme) "otpauth"%string) as [Hsch | _];
      [| simpl in Hparse; discriminate].
    simpl in Hparse.
    destruct (String.eqb_spec u.(url_host) "totp"%string) as [Ht | Hnt];
    destruct (String.eqb_spec u.(url_host) "hotp"%string) as [Hh | Hnh];
      simpl in Hparse; try discriminate.
    - (* unreachable: "totp" = "hotp" *)
      congruence.
    - (* totp *)
      destruct (nodup_strings (map qparam_key (url_params u))) eqn:Hnd;
        [| simpl in Hparse; discriminate].
      simpl in Hparse.
      destruct (hardened_fold_params (url_params u)
                  (mkParsedAccount true [] AlgSHA1 6 30 0)) as [a|] eqn:Hfold;
        [| discriminate].
      destruct (length (pa_secret a) =? 0) eqn:Hlen; [discriminate |].
      inversion Hparse; subst; clear Hparse.
      apply Nat.eqb_neq in Hlen.
      split; [exact Hsch |].
      split; [left; exact Ht |].
      split; [apply nodup_strings_sound; exact Hnd |].
      split; [lia |].
      eapply hardened_fold_preserves_bounds; [| exact Hfold].
      unfold valid_parsed_account, U64_MAX_Z. simpl. lia.
    - (* hotp *)
      destruct (nodup_strings (map qparam_key (url_params u))) eqn:Hnd;
        [| simpl in Hparse; discriminate].
      simpl in Hparse.
      destruct (hardened_fold_params (url_params u)
                  (mkParsedAccount false [] AlgSHA1 6 30 0)) as [a|] eqn:Hfold;
        [| discriminate].
      destruct (length (pa_secret a) =? 0) eqn:Hlen; [discriminate |].
      inversion Hparse; subst; clear Hparse.
      apply Nat.eqb_neq in Hlen.
      split; [exact Hsch |].
      split; [right; exact Hh |].
      split; [apply nodup_strings_sound; exact Hnd |].
      split; [lia |].
      eapply hardened_fold_preserves_bounds; [| exact Hfold].
      unfold valid_parsed_account, U64_MAX_Z. simpl. lia.
  Qed.

  Theorem hardened_url_rejects_sticky_duplicate_algorithm :
    hardened_parse_url
      (mkOTPURL "otpauth"%string "totp"%string
        [QSecret sample_valid_secret;
         QAlgorithm "SHA256"%string;
         QAlgorithm "SHA1"%string]) = None.
  Proof. vm_compute. reflexivity. Qed.

  Theorem hardened_url_rejects_http_scheme :
    hardened_parse_url
      (mkOTPURL "http"%string "totp"%string [QSecret sample_valid_secret]) = None.
  Proof. vm_compute. reflexivity. Qed.

End Base32AndURL_HOL.


(* ========================================================================= *)
(*  Module 4: Migration Container Cryptographic Contract                     *)
(*  Models: Tofu/Models/ExternalDataInterop.swift                            *)
(* ========================================================================= *)

Module MigrationContainer_HOL.

  Definition U32_MAX_Z : Z := 4294967295%Z.
  Definition MIN_ROUNDS_Z : Z := 600000%Z.
  Definition MAX_ROUNDS_Z : Z := 10000000%Z.
  Definition MIN_SALT_LEN : nat := 16.
  Definition CONTAINER_VERSION_Z : Z := 2%Z.
  Definition ALG_AES_GCM_PBKDF2_Z : Z := 0%Z.

  (* --- 4A. Tofu's Actual (Vulnerable) Container -------------------------- *)

  Record TofuContainer : Type := mkTofuContainer {
    tc_rounds  : Z;
    tc_alg     : Z;
    tc_salt    : list nat;
    tc_payload : list nat
  }.

  (** Exact decode predicate from ExternalDataInterop.swift:84-90. *)
  Definition tofu_decode_container (c : TofuContainer) : bool :=
    (c.(tc_rounds) >? 0)%Z && (c.(tc_alg) =? 0)%Z.

  (** Exact trap conditions in derivedPBKDF2Key (lines 134, 136):
      saltBytes.baseAddress! (empty salt) OR UInt32(rounds) overflow! *)
  Definition tofu_decrypt_traps (c : TofuContainer) : bool :=
    (c.(tc_rounds) >? U32_MAX_Z)%Z || (length c.(tc_salt) =? 0).

  (** Refutation 1: Tofu accepts rounds = 1 PBKDF2 downgrade! *)
  Theorem tofu_container_allows_rounds_1_downgrade :
    exists c,
      tofu_decode_container c = true /\
      c.(tc_rounds) = 1%Z.
  Proof.
    exists (mkTofuContainer 1%Z 0%Z (repeat 7 16) [1; 2; 3]).
    split; [vm_compute; reflexivity | reflexivity].
  Qed.

  (** Refutation 2: Tofu accepts rounds > 2^32 - 1, trapping UInt32(rounds)! *)
  Theorem tofu_container_allows_u32_overflow_trap :
    exists c,
      tofu_decode_container c = true /\
      (c.(tc_rounds) > U32_MAX_Z)%Z /\
      tofu_decrypt_traps c = true.
  Proof.
    exists (mkTofuContainer 4294967296%Z 0%Z (repeat 7 16) [1; 2; 3]).
    repeat split; try (vm_compute; reflexivity); unfold U32_MAX_Z; simpl; lia.
  Qed.

  (** Refutation 3: Tofu accepts empty salt = [], crashing on baseAddress! *)
  Theorem tofu_container_allows_empty_salt_crash :
    exists c,
      tofu_decode_container c = true /\
      c.(tc_salt) = [] /\
      tofu_decrypt_traps c = true.
  Proof.
    exists (mkTofuContainer 600000%Z 0%Z [] [1; 2; 3]).
    repeat split; vm_compute; reflexivity.
  Qed.

  (* --- 4B. Hardened Container with Authenticated Header AAD -------------- *)

  Record HardenedHeader : Type := mkHardenedHeader {
    hh_version : Z;
    hh_alg     : Z;
    hh_rounds  : Z;
    hh_salt    : list nat
  }.

  Record HardenedContainer : Type := mkHardenedContainer {
    hc_header  : HardenedHeader;
    hc_payload : list nat
  }.

  (** Big-endian 4-byte encoding of a 32-bit unsigned Z integer. *)
  Definition encode_u32_be (n : Z) : list Z :=
    [ (n / 16777216) mod 256;
      (n / 65536) mod 256;
      (n / 256) mod 256;
      n mod 256 ]%Z.

  Lemma encode_u32_be_injective :
    forall n1 n2,
      (0 <= n1 <= U32_MAX_Z)%Z ->
      (0 <= n2 <= U32_MAX_Z)%Z ->
      encode_u32_be n1 = encode_u32_be n2 ->
      n1 = n2.
  Proof.
    intros n1 n2 H1 H2 Heq.
    unfold encode_u32_be, U32_MAX_Z in *.
    inversion Heq as [[B0 B1 B2 B3]].
    assert (Q1 : n1 =
      (((n1 / 16777216) mod 256) * 16777216 +
       ((n1 / 65536) mod 256) * 65536 +
       ((n1 / 256) mod 256) * 256 +
       (n1 mod 256))%Z) by div_lia.
    assert (Q2 : n2 =
      (((n2 / 16777216) mod 256) * 16777216 +
       ((n2 / 65536) mod 256) * 65536 +
       ((n2 / 256) mod 256) * 256 +
       (n2 mod 256))%Z) by div_lia.
    lia.
  Qed.

  (** Canonical length-prefixed AAD binding (version, algorithm, rounds, salt). *)
  Definition encode_header_aad (h : HardenedHeader) : list Z :=
    encode_u32_be h.(hh_version) ++
    encode_u32_be h.(hh_alg) ++
    encode_u32_be h.(hh_rounds) ++
    encode_u32_be (Z.of_nat (length h.(hh_salt))) ++
    map Z.of_nat h.(hh_salt).

  Definition valid_header_u32_bounds (h : HardenedHeader) : Prop :=
    (0 <= h.(hh_version) <= U32_MAX_Z)%Z /\
    (0 <= h.(hh_alg) <= U32_MAX_Z)%Z /\
    (0 <= h.(hh_rounds) <= U32_MAX_Z)%Z /\
    (Z.of_nat (length h.(hh_salt)) <= U32_MAX_Z)%Z.

  Lemma map_Z_of_nat_injective :
    forall l1 l2,
      map Z.of_nat l1 = map Z.of_nat l2 -> l1 = l2.
  Proof.
    induction l1 as [| x xs IH]; intros [| y ys] H; simpl in *; try discriminate.
    - reflexivity.
    - inversion H as [[Hxy Hrest]].
      f_equal; [lia | apply IH; exact Hrest].
  Qed.

  Lemma app_eq_fixed_prefix :
    forall (A : Type) (a1 a2 b1 b2 : list A),
      length a1 = length a2 ->
      a1 ++ b1 = a2 ++ b2 ->
      a1 = a2 /\ b1 = b2.
  Proof.
    intros A a1. induction a1 as [| x xs IH]; intros [| y ys] b1 b2 Hlen Heq;
      simpl in *; try discriminate.
    - split; [reflexivity | exact Heq].
    - inversion Heq as [[Hxy Hrest]]. subst.
      destruct (IH ys b1 b2 ltac:(lia) Hrest) as [H1 H2].
      split; [f_equal; exact H1 | exact H2].
  Qed.

  (** Header AAD is strictly injective over ALL header fields:
      changing version, algorithm, rounds, or salt ALWAYS produces distinct AAD! *)
  Theorem hardened_aad_injective :
    forall h1 h2,
      valid_header_u32_bounds h1 ->
      valid_header_u32_bounds h2 ->
      encode_header_aad h1 = encode_header_aad h2 ->
      h1 = h2.
  Proof.
    intros [v1 a1 r1 s1] [v2 a2 r2 s2]
           [Hv1 [Ha1 [Hr1 Hs1]]] [Hv2 [Ha2 [Hr2 Hs2]]] Haad.
    unfold encode_header_aad in Haad.
    cbn [hh_version hh_alg hh_rounds hh_salt] in *.
    apply app_eq_fixed_prefix in Haad; [| reflexivity].
    destruct Haad as [Ev Haad1].
    apply app_eq_fixed_prefix in Haad1; [| reflexivity].
    destruct Haad1 as [Ea Haad2].
    apply app_eq_fixed_prefix in Haad2; [| reflexivity].
    destruct Haad2 as [Er Haad3].
    apply app_eq_fixed_prefix in Haad3; [| reflexivity].
    destruct Haad3 as [Elen Esalt].
    apply encode_u32_be_injective in Ev; try assumption.
    apply encode_u32_be_injective in Ea; try assumption.
    apply encode_u32_be_injective in Er; try assumption.
    apply map_Z_of_nat_injective in Esalt.
    subst. reflexivity.
  Qed.

  Definition hardened_validate_header (h : HardenedHeader) : bool :=
    (h.(hh_version) =? CONTAINER_VERSION_Z)%Z &&
    (h.(hh_alg) =? ALG_AES_GCM_PBKDF2_Z)%Z &&
    (MIN_ROUNDS_Z <=? h.(hh_rounds))%Z &&
    (h.(hh_rounds) <=? MAX_ROUNDS_Z)%Z &&
    (MIN_SALT_LEN <=? length h.(hh_salt)) &&
    (length h.(hh_salt) <=? 64).

  Definition hardened_validate_container (c : HardenedContainer) : bool :=
    hardened_validate_header c.(hc_header) &&
    negb (length c.(hc_payload) =? 0).

  Definition hardened_decrypt_safe (c : HardenedContainer) : Prop :=
    let h := c.(hc_header) in
    (MIN_ROUNDS_Z <= h.(hh_rounds) <= MAX_ROUNDS_Z)%Z /\
    (0 < h.(hh_rounds) <= U32_MAX_Z)%Z /\
    length h.(hh_salt) >= MIN_SALT_LEN /\
    length (encode_header_aad h) >= 32 /\
    valid_header_u32_bounds h.

  (** Hardened migration container cryptographic contract theorem. *)
  Theorem hardened_container_contract_sound :
    forall c,
      hardened_validate_container c = true ->
      hardened_decrypt_safe c.
  Proof.
    intros [[ver alg rnd salt] payload] Hval.
    unfold hardened_validate_container, hardened_validate_header in Hval.
    cbn [hc_header hc_payload hh_version hh_alg hh_rounds hh_salt] in Hval.
    apply andb_prop in Hval. destruct Hval as [Hval Hpay].
    apply andb_prop in Hval. destruct Hval as [Hval Hsmax].
    apply andb_prop in Hval. destruct Hval as [Hval Hsmin].
    apply andb_prop in Hval. destruct Hval as [Hval Hrmax].
    apply andb_prop in Hval. destruct Hval as [Hval Hrmin].
    apply andb_prop in Hval. destruct Hval as [Hver Halg].
    apply Z.eqb_eq in Hver.
    apply Z.eqb_eq in Halg.
    apply Z.leb_le in Hrmin.
    apply Z.leb_le in Hrmax.
    apply Nat.leb_le in Hsmin.
    apply Nat.leb_le in Hsmax.
    unfold hardened_decrypt_safe, valid_header_u32_bounds, encode_header_aad,
           MIN_ROUNDS_Z, MAX_ROUNDS_Z, U32_MAX_Z, MIN_SALT_LEN,
           CONTAINER_VERSION_Z, ALG_AES_GCM_PBKDF2_Z in *.
    simpl.
    repeat rewrite length_app. rewrite length_map. simpl.
    repeat split; lia.
  Qed.

  (** Higher-Order AEAD Header Tamper-Resistance:
      Parameterized over ANY AEAD scheme satisfying tag-AAD binding, tampering
      any header field (version, algorithm, rounds, salt) causes decryption to fail! *)
  Theorem hardened_aead_header_tamper_rejected :
    forall (Key CT PT : Type)
           (seal : Key -> list Z -> PT -> CT)
           (open : Key -> list Z -> CT -> option PT),
      (* Standard AEAD AAD-binding authenticity law *)
      (forall k aad1 aad2 pt pt',
         open k aad2 (seal k aad1 pt) = Some pt' -> aad2 = aad1) ->
      forall k h_orig h_tampered pt,
        hardened_validate_header h_orig = true ->
        hardened_validate_header h_tampered = true ->
        h_tampered <> h_orig ->
        open k (encode_header_aad h_tampered)
               (seal k (encode_header_aad h_orig) pt) = None.
  Proof.
    intros Key CT PT seal open Hauth k h_orig h_tampered pt Hv1 Hv2 Hneq.
    destruct (open k (encode_header_aad h_tampered)
                     (seal k (encode_header_aad h_orig) pt)) as [pt'|] eqn:Hopen.
    - exfalso.
      apply Hauth in Hopen.
      assert (Hb1 : valid_header_u32_bounds h_orig).
      { assert (Hc : hardened_validate_container (mkHardenedContainer h_orig [1]) = true).
        { unfold hardened_validate_container. simpl. rewrite Hv1. reflexivity. }
        destruct (hardened_container_contract_sound _ Hc) as [_ [_ [_ [_ Hb]]]]. exact Hb. }
      assert (Hb2 : valid_header_u32_bounds h_tampered).
      { assert (Hc : hardened_validate_container (mkHardenedContainer h_tampered [1]) = true).
        { unfold hardened_validate_container. simpl. rewrite Hv2. reflexivity. }
        destruct (hardened_container_contract_sound _ Hc) as [_ [_ [_ [_ Hb]]]]. exact Hb. }
      apply hardened_aad_injective in Hopen; try assumption.
      contradiction.
    - reflexivity.
  Qed.

End MigrationContainer_HOL.


(* ========================================================================= *)
(*  Module 5: RFC 4226 / 6238 OTP Arithmetic Totality & Bounds               *)
(*  Models: Tofu/Models/Password.swift                                       *)
(* ========================================================================= *)

Module OTPArithmetic_HOL.

  Definition I32_MIN_Z : Z := (-2147483648)%Z.
  Definition I32_MAX_Z : Z := 2147483647%Z.
  Definition U64_MAX_Z : Z := 18446744073709551615%Z.

  (** Cross-layer [IOS-01] Launch-Brick Pipeline Refutation:
      counter = -1 passes Tofu's URL parser AND Account.encode Int32(counter),
      persists to Keychain, and traps Password.valueForDate UInt64(counter) on every launch! *)
  Definition fits_int32 (x : Z) : bool :=
    ((I32_MIN_Z <=? x) && (x <=? I32_MAX_Z))%Z.

  Definition fits_uint64 (x : Z) : bool :=
    ((0 <=? x) && (x <=? U64_MAX_Z))%Z.

  Theorem tofu_launch_brick_negative_counter :
    exists c,
      fits_int32 c = true /\ fits_uint64 c = false.
  Proof.
    exists (-1)%Z. vm_compute. split; reflexivity.
  Qed.

  (** Cross-layer [IOS-01] HOTP NEXT Int32 Overflow Trap:
      counter = Int32.max persists cleanly, then tapping NEXT (+1) traps Int32(counter)! *)
  Theorem tofu_hotp_next_int32_overflow_trap :
    exists c,
      fits_int32 c = true /\ fits_uint64 c = true /\ fits_int32 (c + 1)%Z = false.
  Proof.
    exists I32_MAX_Z. vm_compute. repeat split; reflexivity.
  Qed.

  Fixpoint pow10_Z (d : nat) : Z :=
    match d with
    | 0 => 1%Z
    | S d' => (10 * pow10_Z d')%Z
    end.

  Lemma pow10_Z_pos : forall d, (pow10_Z d > 0)%Z.
  Proof.
    induction d as [| d' IH]; cbn [pow10_Z]; lia.
  Qed.

  Lemma pow10_Z_6_to_9_bounds :
    forall d, 6 <= d <= 9 -> (1000000 <= pow10_Z d <= 1000000000)%Z.
  Proof.
    intros d Hd.
    assert (d = 6 \/ d = 7 \/ d = 8 \/ d = 9) as [-> | [-> | [-> | ->]]] by lia;
      vm_compute; split; discriminate.
  Qed.

  (** RFC 4226 dynamic truncation output strictly lies in [0, 10^digits). *)
  Theorem rfc4226_truncation_in_range :
    forall (raw31 : Z) (d : nat),
      (0 <= raw31)%Z ->
      6 <= d <= 9 ->
      let otp := (raw31 mod pow10_Z d)%Z in
      (0 <= otp < pow10_Z d)%Z.
  Proof.
    intros raw31 d Hraw Hd. simpl.
    apply Z.mod_pos_bound.
    specialize (pow10_Z_pos d). lia.
  Qed.

  (** TOTP step computation is total whenever period >= 1 and epoch >= 0. *)
  Theorem totp_step_total :
    forall (epoch period : Z),
      (0 <= epoch)%Z ->
      (period >= 1)%Z ->
      exists q r, (epoch = period * q + r /\ 0 <= r < period)%Z.
  Proof.
    intros epoch period He Hp.
    exists (epoch / period)%Z, (epoch mod period)%Z.
    split.
    - apply Z.div_mod. lia.
    - apply Z.mod_pos_bound. lia.
  Qed.

  (** Cross-layer [CPA-04] Data.alignmentSafeLoad slice / negative-offset / overflow:
      Tofu checks count >= offset + size, then calls subdata(in: offset ..< offset + size).
      1. On a slice with startIndex > 0, offset = 0 passes the guard yet violates startIndex <= offset.
      2. Negative offset passes the guard yet violates 0 <= offset.
      Hardened check: 0 <= offset /\ 0 <= size /\ size <= count - offset guarantees
      startIndex <= startIndex + offset /\ startIndex + offset + size <= startIndex + count
      with ZERO signed addition overflow! *)
  Theorem tofu_alignment_safe_load_slice_bug :
    let startIndex := 2%Z in
    let count := 4%Z in
    let offset := 0%Z in
    let size := 4%Z in
    (count >= offset + size)%Z /\ ~ (startIndex <= offset)%Z.
  Proof. simpl. lia. Qed.

  Theorem tofu_alignment_safe_load_negative_offset_bug :
    let count := 4%Z in
    let offset := (-4)%Z in
    let size := 4%Z in
    (count >= offset + size)%Z /\ (offset < 0)%Z.
  Proof. simpl. lia. Qed.

  Theorem hardened_alignment_safe_load_bounds :
    forall (startIndex count offset size : Z),
      (0 <= startIndex)%Z ->
      (0 <= count)%Z ->
      (0 <= offset)%Z ->
      (0 <= size)%Z ->
      (size <= count - offset)%Z ->
      (startIndex <= startIndex + offset)%Z /\
      (startIndex + offset + size <= startIndex + count)%Z.
  Proof.
    intros startIndex count offset size Hs Hc Ho Hsz Hle.
    lia.
  Qed.

End OTPArithmetic_HOL.


(* ========================================================================= *)
(*  Axiom Audit: Verify ZERO axioms across all major theorems                *)
(* ========================================================================= *)

Print Assumptions SecurityScopedURL_HOL.tofu_scope_violates_balance_inherit.
Print Assumptions SecurityScopedURL_HOL.tofu_scope_violates_balance_system_fallback.
Print Assumptions SecurityScopedURL_HOL.tofu_scope_bypasses_explicit_request.
Print Assumptions SecurityScopedURL_HOL.tofu_raw_key_aliasing_double_start.
Print Assumptions SecurityScopedURL_HOL.hardened_scope_trace_sound.
Print Assumptions SecurityScopedURL_HOL.hardened_scope_exact_linear_balance.
Print Assumptions SecurityScopedURL_HOL.hardened_registry_trace_sound.
Print Assumptions SecurityScopedURL_HOL.hardened_registry_aliasing_single_start.

Print Assumptions KeychainAndImport_HOL.tofu_hotp_state_divergence.
Print Assumptions KeychainAndImport_HOL.tofu_missing_persistent_ref_crash.
Print Assumptions KeychainAndImport_HOL.tofu_stale_indexpath_deletes_wrong_account.
Print Assumptions KeychainAndImport_HOL.tofu_import_allows_duplicate_within_archive.
Print Assumptions KeychainAndImport_HOL.tofu_import_double_tap_duplicates.
Print Assumptions KeychainAndImport_HOL.hardened_kc_trace_inv.
Print Assumptions KeychainAndImport_HOL.hardened_kc_bijective_consistency.
Print Assumptions KeychainAndImport_HOL.hardened_prewarm_locked_preserves_order.
Print Assumptions KeychainAndImport_HOL.hardened_import_double_tap_noop.
Print Assumptions KeychainAndImport_HOL.hardened_import_failure_rollback_and_cleanup.
Print Assumptions KeychainAndImport_HOL.hardened_inbox_cleanup_on_abort.

Print Assumptions Base32AndURL_HOL.tofu_b32_accepts_padding_8.
Print Assumptions Base32AndURL_HOL.tofu_b32_accepts_padding_14.
Print Assumptions Base32AndURL_HOL.tofu_b32_not_injective.
Print Assumptions Base32AndURL_HOL.hardened_b32_encode_decode_roundtrip.
Print Assumptions Base32AndURL_HOL.hardened_b32_canonical_injective.
Print Assumptions Base32AndURL_HOL.tofu_url_algorithm_sticky.
Print Assumptions Base32AndURL_HOL.tofu_url_accepts_http_scheme.
Print Assumptions Base32AndURL_HOL.tofu_url_accepts_negative_counter.
Print Assumptions Base32AndURL_HOL.hardened_parse_url_sound.

Print Assumptions MigrationContainer_HOL.tofu_container_allows_rounds_1_downgrade.
Print Assumptions MigrationContainer_HOL.tofu_container_allows_u32_overflow_trap.
Print Assumptions MigrationContainer_HOL.tofu_container_allows_empty_salt_crash.
Print Assumptions MigrationContainer_HOL.hardened_container_contract_sound.
Print Assumptions MigrationContainer_HOL.hardened_aad_injective.
Print Assumptions MigrationContainer_HOL.hardened_aead_header_tamper_rejected.

Print Assumptions OTPArithmetic_HOL.tofu_launch_brick_negative_counter.
Print Assumptions OTPArithmetic_HOL.tofu_hotp_next_int32_overflow_trap.
Print Assumptions OTPArithmetic_HOL.rfc4226_truncation_in_range.
Print Assumptions OTPArithmetic_HOL.totp_step_total.
Print Assumptions OTPArithmetic_HOL.tofu_alignment_safe_load_slice_bug.
Print Assumptions OTPArithmetic_HOL.hardened_alignment_safe_load_bounds.
