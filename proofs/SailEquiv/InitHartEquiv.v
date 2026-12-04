(** * A related boot state for the RocqVM hart constructor *)

From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions fin gmap.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Hart CSR PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge PCBridge XRegBridge
  ClockBridge MachineRegisterEquiv HartStateEquiv SailPostlude StepEquiv
  SailIrqUpdate.

Open Scope Z_scope.

(** Configure the generated register file for the handwritten boot convention.
    The PMA region list is supplied by the caller so the boot state can be
    reused with different RAM profiles. *)
Definition sail_boot_state (regions : list ST.PMA_Region)
    (entry_pc dtb_addr : word64) (hid : nat) : ST.regstate :=
  let s := ST.register_set (ST.R_list_PMA_Region ST.pma_regions) regions
    ST.init_regstate in
  let s := ST.register_set SailIrqUpdate.r_mtimecmp
    (clint_get_mtimecmp init_clint_state hid) s in
  let s := ST.register_set (ST.R_bitvector_64 ST.stimecmp)
    (csr_stimecmp init_csr_state) s in
  let s := ST.register_set (ST.R_bitvector_64 ST.mstatus)
    (csr_mstatus init_csr_state) s in
  let s := ST.register_set SailPostlude.sail_misa_reg (csr_misa init_csr_state) s in
  let s := ST.register_set SailPostlude.sail_hart_state_reg (ST.HART_ACTIVE tt) s in
  let s := ST.register_set SailPostlude.sail_priv_reg ST.Machine s in
  let s := ST.register_set (ST.R_bitvector_64 ST.mhartid) (Z_to_bv 64 (Z.of_nat hid)) s in
  let s := ST.register_set (ST.R_bitvector_64 ST.x11) dtb_addr s in
  let s := ST.register_set (ST.R_bitvector_64 ST.x10) (Z_to_bv 64 (Z.of_nat hid)) s in
  put_sail_pc (put_sail_nextpc s entry_pc) entry_pc.

Local Ltac solve_boot_word := first [reflexivity | apply bv_eq; reflexivity].

(* The GPR and FPR bridges enumerate exactly the 32 values of a register
   index. Split on the numeric index while keeping the boot inputs symbolic. *)
Local Ltac solve_boot_reg_index index value remaining :=
  lazymatch remaining with
  | O => lia
  | S ?n =>
      destruct (Z.eq_dec index value) as [-> | ?];
      [ repeat first [rewrite bool_decide_true by reflexivity
                     | rewrite bool_decide_false by discriminate]; solve_boot_word
      | let next := eval compute in (value + 1) in
        solve_boot_reg_index index next n ]
  end.

Local Ltac boot_reg_cases r :=
  generalize (bv_unsigned_in_range 5 r);
  generalize (bv_unsigned r); intros index Hindex;
  change (0 <= index < 32) in Hindex;
  solve_boot_reg_index index 0 32%nat.

Lemma sail_boot_xregs regions entry_pc dtb_addr hid :
  R_xregs (init_hart_state entry_pc dtb_addr hid)
    (sail_boot_state regions entry_pc dtb_addr hid).
Proof.
  intro r.
  unfold read_xreg, sail_xread, sail_xreg.
  cbn [init_hart_state hart_xregs].
  boot_reg_cases r.
Qed.

Lemma sail_boot_fregs regions entry_pc dtb_addr hid :
  R_fregs (init_hart_state entry_pc dtb_addr hid)
    (sail_boot_state regions entry_pc dtb_addr hid).
Proof.
  intro r.
  unfold sail_fread, sail_freg.
  cbn [init_hart_state hart_fregs].
  boot_reg_cases r.
Qed.

Local Lemma boot_zero_vector_access {A} `{Inhabited A} (zero : A) i :
  (0 <= i < 64)%Z ->
  vec_access_dec (vector_init 64 zero) i = zero.
Proof.
  intro Hi.
  unfold vec_access_dec.
  change (access_list_dec (List.repeat zero 64%nat) i = zero).
  unfold access_list_dec, access_list_inc, length_list.
  rewrite List.repeat_length.
  replace (Z.of_nat 64 - 1) with 63 by reflexivity.
  destruct (63 - i <? 0) eqn:Hneg.
  - apply Z.ltb_lt in Hneg. lia.
  - apply List.nth_repeat_lt, Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia. lia.
Qed.

Local Lemma boot_pmp_index_range (i : Fin.t 16) :
  0 <= Z.of_nat (proj1_sig (Fin.to_nat i)) < 64.
Proof.
  destruct (Fin.to_nat i) as [n Hn]. simpl.
  split; [apply Nat2Z.is_nonneg |].
  change (Z.of_nat n < Z.of_nat 64).
  apply Nat2Z.inj_lt. lia.
Qed.

Lemma sail_boot_pmp regions entry_pc dtb_addr hid :
  R_pmp (hart_csr (init_hart_state entry_pc dtb_addr hid))
    (sail_boot_state regions entry_pc dtb_addr hid).
Proof.
  constructor; intro i.
  - unfold sail_pmpcfg_at.
    change (Z_to_bv 8 0 =
      vec_access_dec (vector_init 64 (@inhabitant (mword 8) Values.dummy_mword))
        (Z.of_nat (proj1_sig (Fin.to_nat i)))).
    rewrite boot_zero_vector_access by apply boot_pmp_index_range.
    solve_boot_word.
  - unfold sail_pmpaddr_at.
    change (Z_to_bv 64 0 =
      vec_access_dec (vector_init 64 (@inhabitant (mword 64) Values.dummy_mword))
        (Z.of_nat (proj1_sig (Fin.to_nat i)))).
    rewrite boot_zero_vector_access by apply boot_pmp_index_range.
    solve_boot_word.
Qed.

Theorem sail_boot_state_agrees regions entry_pc dtb_addr hid :
  R_hart (init_hart_state entry_pc dtb_addr hid)
    (sail_boot_state regions entry_pc dtb_addr hid).
Proof.
  constructor.
  - solve_boot_word.
  - apply sail_boot_xregs.
  - solve_boot_word.
  - constructor; solve_boot_word.
  - constructor; solve_boot_word.
  - constructor; solve_boot_word.
  - split; solve_boot_word.
  - solve_boot_word.
  - apply sail_boot_fregs.
  - solve_boot_word.
  - apply sail_boot_pmp.
  - unfold R_wait. split.
    + split.
      * intro Hwaiting. discriminate Hwaiting.
      * intros (reason & info & Hwaiting). discriminate Hwaiting.
    + split; intro Hactive; reflexivity.
  - constructor; solve_boot_word.
Qed.

Theorem sail_boot_bare_boundary regions entry_pc dtb_addr hid :
  R_bare_boundary (init_hart_state entry_pc dtb_addr hid)
    (sail_boot_state regions entry_pc dtb_addr hid).
Proof.
  constructor.
  - constructor; try solve_boot_word.
    + apply sail_boot_state_agrees.
    + intros i Hi.
      change (Sail._get_Pmpcfg_ent_A
        (vec_access_dec (vector_init 64 (@inhabitant (mword 8) Values.dummy_mword)) i) = Z_to_bv 2 0).
      rewrite boot_zero_vector_access by lia.
      solve_boot_word.
  - solve_boot_word.
  - unfold SailIrqUpdate.r_mtimecmp, SailIrqUpdate.r_mtime.
    change (@Sail.zopz0zIzJ_u 64 (clint_get_mtimecmp init_clint_state hid)
      (@inhabitant (mword 64) Values.dummy_mword) = false).
    unfold clint_get_mtimecmp.
    change (@Sail.zopz0zIzJ_u 64 (default (Z_to_bv 64 (-1)) ((∅ : gmap nat word64) !! hid))
      (@inhabitant (mword 64) Values.dummy_mword) = false).
    rewrite lookup_empty. reflexivity.
  - solve_boot_word.
  - solve_boot_word.
Qed.
