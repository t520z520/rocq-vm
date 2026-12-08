
(** * Exact PMP address register writes in the configured Sail machine *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquivTor PmpEquivTorIndexed
  ScalarAccessPmpScan HartStateEquiv CsrEquiv_PlainRw SailIrqUpdate Sv39EquivTlbFill.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_pmp_write_addr_value_agrees locked next_locked old (value : word64) :
  Sail.pmpWriteAddr locked next_locked old value =
  if locked || next_locked then old else legalize_pmpaddr value.
Proof.
  unfold Sail.pmpWriteAddr.
  destruct (locked || next_locked); [reflexivity|].
  assert (Hslice : @subrange_vec_dec 64 value 53 0 = bv_extract 0 54 value).
  { unfold subrange_vec_dec; rewrite autocast_refl;
    unfold to_word_idx; rewrite MachineWord.cast_idx_refl; reflexivity. }
  change (zext64 (@subrange_vec_dec 64 value 53 0) = legalize_pmpaddr value).
  rewrite Hslice. unfold zext64, legalize_pmpaddr.
  apply bv_eq. rewrite bv_zero_extend_unsigned by (change (54 <= 64)%N; reflexivity || lia).
  rewrite bv_extract_unsigned, bv_and_unsigned.
  change (bv_wrap 54 (Z.shiftr (bv_unsigned value) 0) = Z.land (bv_unsigned value) (Z.ones 54)).
  now rewrite Z.shiftr_0_r, bv_wrap_land.
Qed.

Lemma scalar_pmp_tor_locked_agrees (cfg : bv 8) :
  Sail.pmpTORLocked cfg =
  (pmpcfg_L cfg && match pmpcfg_mode cfg with PmpTOR => true | _ => false end).
Proof.
  assert (Hslice : Sail._get_Pmpcfg_ent_A cfg = bv_extract 3 2 cfg).
  { unfold Sail._get_Pmpcfg_ent_A, subrange_vec_dec; rewrite autocast_refl;
    unfold to_word_idx; rewrite MachineWord.cast_idx_refl; reflexivity. }
  unfold Sail.pmpTORLocked. fold (Sail.pmpLocked cfg).
  rewrite ScalarAccessPmpScan.scalar_pmp_locked_eq, Hslice.
  unfold pmpcfg_mode.
  destruct (pmpcfg_L cfg); cbn [andb]; [|reflexivity].
  set (mode := bv_extract 3 2 cfg).
  assert (Hmode : bv_unsigned mode = 0 \/ bv_unsigned mode = 1 \/
    bv_unsigned mode = 2 \/ bv_unsigned mode = 3).
  { pose proof (bv_unsigned_in_range 2 mode) as Hrange.
    change (bv_modulus 2) with 4 in Hrange. lia. }
  destruct Hmode as [Hmode | [Hmode | [Hmode | Hmode]]].
  - assert (mode = Z_to_bv 2 0) by (apply bv_eq; exact Hmode). now rewrite H.
  - assert (mode = Z_to_bv 2 1) by (apply bv_eq; exact Hmode). now rewrite H.
  - assert (mode = Z_to_bv 2 2) by (apply bv_eq; exact Hmode). now rewrite H.
  - assert (mode = Z_to_bv 2 3) by (apply bv_eq; exact Hmode). now rewrite H.
Qed.

Definition scalar_sail_pmpaddr_reg : ST.register := ST.R_vector_64_bitvector_64 ST.pmpaddr_n.

Definition scalar_sail_pmpaddr_write_value s index (value : word64) : word64 :=
  Sail.pmpWriteAddr (Sail.pmpLocked (sail_pmpcfg s index))
    (Sail.pmpTORLocked (sail_pmpcfg s (index + 1))) (sail_pmpaddr s index) value.

Definition scalar_sail_pmpaddr_write_state s index (value : word64) :=
  ST.register_set scalar_sail_pmpaddr_reg
    (vec_update_dec (ST.register_lookup scalar_sail_pmpaddr_reg s) index
      (scalar_sail_pmpaddr_write_value s index value)) s.

Theorem sail_pmpaddr_read_exact fallback s index :
  exists tr, sail_run (with_registers fallback) (Sail.pmpReadAddrReg index)
    s (sail_pmpaddr s index) s tr.
Proof.
  unfold Sail.pmpReadAddrReg, sail_pmpaddr.
  eexists. econstructor; [reflexivity |]. econstructor; [reflexivity |]. constructor.
Qed.

Theorem sail_pmpaddr_write_exact fallback s index value :
  0 <= index < 16 ->
  exists tr, sail_run (with_registers fallback) (Sail.pmpWriteAddrReg index value)
    s tt (scalar_sail_pmpaddr_write_state s index value) tr.
Proof.
  intros Hrange.
  unfold Sail.pmpWriteAddrReg.
  assert (Hactive : (index <? Sail.sys_pmp_usable_count) = true)
    by (apply Z.ltb_lt; exact (proj2 Hrange)).
  rewrite Hactive.
  assert (Hnext : (index + 1 <? 64) = true) by (apply Z.ltb_lt; lia).
  unfold scalar_sail_pmpaddr_write_state, scalar_sail_pmpaddr_write_value, sail_pmpcfg, sail_pmpaddr.
  eexists.
  econstructor; [reflexivity |].
  cbn beta. econstructor; [reflexivity |].
  cbn beta. rewrite Hnext. econstructor; [reflexivity |].
  cbn beta.
  econstructor; [reflexivity |]. cbn beta.
  econstructor; [reflexivity | constructor].
Qed.

Definition scalar_pmpaddr0_csr : csr_addr := Z_to_bv 12 0x3b0.

Theorem sail_pmpaddr0_csr_read_exact fallback s :
  exists tr, sail_run (with_registers fallback) (Sail.read_CSR scalar_pmpaddr0_csr)
    s (sail_pmpaddr s 0) s tr.
Proof. exact (sail_pmpaddr_read_exact fallback s 0). Qed.

Theorem sail_pmpaddr0_csr_write_exact fallback s (value : word64) :
  let changed := scalar_sail_pmpaddr_write_state s 0 value in
  exists tr, sail_run (with_registers fallback) (Sail.write_CSR scalar_pmpaddr0_csr value)
    s (@Values.Ok word64 unit (scalar_sail_pmpaddr_write_value s 0 value)) changed tr.
Proof.
  intros changed.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.pmpWriteAddrReg 0 value) (fun _ =>
      ST.Defs.bind (Sail.pmpReadAddrReg 0) (fun readback =>
        ST.returnM (@Values.Ok word64 unit readback))))
    s (@Values.Ok word64 unit (scalar_sail_pmpaddr_write_value s 0 value)) changed tr).
  assert (Hlookup : sail_pmpaddr changed 0 = scalar_sail_pmpaddr_write_value s 0 value).
  { unfold sail_pmpaddr, changed, scalar_sail_pmpaddr_write_state, scalar_sail_pmpaddr_reg.
    rewrite register_lookup_set_same, sv39_vec_access_dec_update by lia. reflexivity. }
  eapply SailIrqUpdate.bind_exists with (v := tt) (s1 := changed).
  - apply sail_pmpaddr_write_exact. lia.
  - cbn beta.
    eapply SailIrqUpdate.bind_exists with (v := sail_pmpaddr changed 0) (s1 := changed).
    + apply sail_pmpaddr_read_exact.
    + cbn beta.
      change (exists tr, sail_run (with_registers fallback)
        (ST.returnM (@Values.Ok word64 unit (sail_pmpaddr changed 0)))
        changed (@Values.Ok word64 unit (scalar_sail_pmpaddr_write_value s 0 value)) changed tr).
      rewrite Hlookup. apply SailIrqUpdate.return_runs.
Qed.


Lemma scalar_pmpaddr0_lock_agrees cs s :
  R_pmp cs s ->
  pmpaddr_locked (csr_pmp cs) pmp0 =
    (Sail.pmpLocked (sail_pmpcfg s 0) || Sail.pmpTORLocked (sail_pmpcfg s 1)).
Proof.
  intros [Hcfg _].
  assert (Hself : pmp_cfg (csr_pmp cs) pmp0 = sail_pmpcfg s 0) by exact (Hcfg pmp0).
  assert (Hnext : pmp_cfg (csr_pmp cs) pmp1 = sail_pmpcfg s 1) by exact (Hcfg pmp1).
  unfold pmpaddr_locked.
  change ((pmpcfg_L (pmp_cfg (csr_pmp cs) pmp0) ||
    match lt_dec 1 16 with
    | left Hlt =>
        let next := pmp_cfg (csr_pmp cs) (Fin.of_nat_lt Hlt) in
        pmpcfg_L next && match pmpcfg_mode next with PmpTOR => true | _ => false end
    | right _ => false
    end) =
      (Sail.pmpLocked (sail_pmpcfg s 0) || Sail.pmpTORLocked (sail_pmpcfg s 1))).
  destruct (lt_dec 1 16) as [Hlt|Hlt]; [|lia].
  assert (Hfin : Fin.of_nat_lt Hlt = pmp1) by apply Fin.of_nat_ext.
  rewrite Hfin, Hself, Hnext.
  rewrite ScalarAccessPmpScan.scalar_pmp_locked_eq, scalar_pmp_tor_locked_agrees.
  reflexivity.
Qed.

Theorem scalar_pmpaddr0_csr_write_agrees cs cs' s value :
  R_pmp cs s ->
  csr_write cs PrivM scalar_pmpaddr0_csr value = Some cs' ->
  pmp_addr (csr_pmp cs') pmp0 = scalar_sail_pmpaddr_write_value s 0 value.
Proof.
  intros Hrel Hwrite.
  pose proof (scalar_pmpaddr0_lock_agrees cs s Hrel) as Hlock.
  assert (Hold : pmp_addr (csr_pmp cs) pmp0 = sail_pmpaddr s 0) by exact (R_pmp_addr _ _ Hrel pmp0).
  inversion Hwrite; subst cs'; clear Hwrite.
  change (pmp_addr (write_pmpaddr_idx (csr_pmp cs) 0 value) pmp0 =
    scalar_sail_pmpaddr_write_value s 0 value).
  unfold scalar_sail_pmpaddr_write_value.
  rewrite scalar_pmp_write_addr_value_agrees.
  change (pmp_addr (write_pmpaddr_idx (csr_pmp cs) 0 value) pmp0 =
    if Sail.pmpLocked (sail_pmpcfg s 0) || Sail.pmpTORLocked (sail_pmpcfg s 1)
    then sail_pmpaddr s 0 else legalize_pmpaddr value).
  rewrite <- Hlock, <- Hold.
  unfold write_pmpaddr_idx.
  destruct (lt_dec 0 16) as [Hlt|Hlt]; [|lia].
  assert (Hfin : Fin.of_nat_lt Hlt = pmp0) by apply Fin.of_nat_ext.
  rewrite Hfin.
  destruct (pmpaddr_locked (csr_pmp cs) pmp0); [reflexivity |].
  cbn [pmp_addr]. now rewrite bool_decide_true.
Qed.

Corollary sail_pmpaddr0_csr_write_related fallback cs cs' s value :
  R_pmp cs s ->
  csr_write cs PrivM scalar_pmpaddr0_csr value = Some cs' ->
  exists tr, sail_run (with_registers fallback) (Sail.write_CSR scalar_pmpaddr0_csr value)
    s (@Values.Ok word64 unit (pmp_addr (csr_pmp cs') pmp0))
    (scalar_sail_pmpaddr_write_state s 0 value) tr.
Proof.
  intros Hrel Hwrite.
  rewrite (scalar_pmpaddr0_csr_write_agrees cs cs' s value Hrel Hwrite).
  apply sail_pmpaddr0_csr_write_exact.
Qed.

