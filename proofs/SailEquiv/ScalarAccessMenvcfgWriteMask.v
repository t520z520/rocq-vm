(** * Machine menvcfg legalization in the configured FIOM/STCE profile *)
From Stdlib Require Import List ZArith Lia Bool NArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require sail_riscv_types.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  ClockBridge SailIrqUpdate PrivEquiv_MretSret IrqEquivTimer IrqEquivSelect
  IrqEquivMtiComposition CsrEquiv_TrapCsrs.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_menvcfg_addr : csr_addr := Z_to_bv 12 0x30a.
Definition scalar_menvcfg_reg : ST.register := ST.R_bitvector_64 ST.menvcfg.

Definition scalar_menvcfg_fields (fiom stce : bool) : word64 :=
  bv_set_bit (bv_set_bit (Z_to_bv 64 0) 0 fiom) 63 stce.

Definition scalar_menvcfg_fiom_stce_only (old : word64) : Prop :=
  exists fiom stce, old = scalar_menvcfg_fields fiom stce.

Local Lemma scalar_menvcfg_fields_bit fiom stce j :
  (j < 64)%N ->
  bv_bit (scalar_menvcfg_fields fiom stce) j =
    if N.eqb j 63 then stce else if N.eqb j 0 then fiom else false.
Proof.
  intro Hj. unfold scalar_menvcfg_fields.
  destruct (N.eqb_spec j 63) as [-> | Hhigh].
  - apply bv_set_bit_same64. lia.
  - rewrite bv_set_bit_other64 by lia.
    destruct (N.eqb_spec j 0) as [-> | Hlow].
    + apply bv_set_bit_same64. lia.
    + rewrite bv_set_bit_other64 by lia.
      change (Z.testbit 0 (Z.of_N j) = false). apply Z.bits_0.
Qed.

Theorem scalar_menvcfg_source_mask_fields value :
  bv_and value menvcfg_writable_mask =
    scalar_menvcfg_fields (bv_bit value 0) (bv_bit value 63).
Proof.
  apply bv64_eq_by_testbit. intros j Hj.
  rewrite bv_bit_and_64 by exact Hj.
  assert (Hmask : menvcfg_writable_mask = scalar_menvcfg_fields true true)
    by (apply bv_eq; vm_compute; reflexivity).
  rewrite Hmask.
  rewrite !scalar_menvcfg_fields_bit by exact Hj.
  destruct (N.eqb_spec j 63) as [-> | Hhigh]; [apply andb_true_r |].
  destruct (N.eqb_spec j 0) as [-> | Hlow]; [apply andb_true_r | apply andb_false_r].
Qed.

Local Lemma scalar_menvcfg_bit_as_word value j :
  (j < 64)%N ->
  @bv_extract 64 j 1 value = Z_to_bv 1 (Z.b2z (bv_bit value j)).
Proof.
  intro Hj. apply bv1_eq_of_bit. rewrite bv_bit_extract_gen by lia.
  rewrite N.add_0_r.
  destruct (bv_bit value j); reflexivity.
Qed.

Local Lemma scalar_menvcfg_sail_fiom value :
  Sail._get_MEnvcfg_FIOM value = Z_to_bv 1 (Z.b2z (bv_bit value 0)).
Proof.
  unfold Sail._get_MEnvcfg_FIOM, subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx. rewrite !MachineWord.cast_idx_refl.
  change (bv_extract 0 1 value = Z_to_bv 1 (Z.b2z (bv_bit value 0))).
  exact (scalar_menvcfg_bit_as_word value 0 ltac:(lia)).
Qed.

Local Lemma scalar_menvcfg_sail_stce value :
  Sail._get_MEnvcfg_STCE value = Z_to_bv 1 (Z.b2z (bv_bit value 63)).
Proof.
  unfold Sail._get_MEnvcfg_STCE, subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx. rewrite !MachineWord.cast_idx_refl.
  change (bv_extract 63 1 value = Z_to_bv 1 (Z.b2z (bv_bit value 63))).
  exact (scalar_menvcfg_bit_as_word value 63 ltac:(lia)).
Qed.

Theorem sail_legalize_menvcfg_fiom_stce_agrees old value :
  scalar_menvcfg_fiom_stce_only old ->
  Sail.legalize_menvcfg old value = ST.returnM (bv_and value menvcfg_writable_mask).
Proof.
  intros (old_fiom & old_stce & Hold).
  assert (HLPE : Sail.hartSupports ST.Ext_Zicfilp = ST.returnM false) by (vm_compute; reflexivity).
  assert (HSSE : Sail.hartSupports ST.Ext_Zicfiss = ST.returnM false) by (vm_compute; reflexivity).
  assert (HCBZE : Sail.currentlyEnabled ST.Ext_Zicboz = ST.returnM false) by (vm_compute; reflexivity).
  assert (HCBC : Sail.currentlyEnabled ST.Ext_Zicbom = ST.returnM false) by (vm_compute; reflexivity).
  assert (HPMM : Sail.currentlyEnabled ST.Ext_Smnpm = ST.returnM false) by (vm_compute; reflexivity).
  assert (HDTE : Sail.hartSupports ST.Ext_Ssdbltrp = ST.returnM false) by (vm_compute; reflexivity).
  assert (HADUE : Sail.currentlyEnabled ST.Ext_Svadu = ST.returnM false) by (vm_compute; reflexivity).
  assert (HCDE : Sail.currentlyEnabled ST.Ext_Smcdeleg = ST.returnM false) by reflexivity.
  assert (HPBMTE : Sail.currentlyEnabled ST.Ext_Svpbmt = ST.returnM false) by (vm_compute; reflexivity).
  unfold Sail.legalize_menvcfg, Sail.Mk_MEnvcfg.
  rewrite HLPE, HSSE, HCBZE, HCBC, SailIrqUpdate.Sstc_true, HPMM, HDTE, HADUE, HCDE, HPBMTE.
  unfold ST.Defs.and_boolM.
  change Sail.sys_enable_writable_fiom with true.
  cbn [ST.Defs.bind ST.Defs.returnR ST.Defs.returnm ST.returnM ST.Interface.iMon_bind
    sail_riscv_types.Defs.bind sail_riscv_types.Defs.returnR sail_riscv_types.Defs.returnm
    sail_riscv_types.returnM sail_riscv_types.Interface.iMon_bind].
  rewrite scalar_menvcfg_sail_fiom, scalar_menvcfg_sail_stce, scalar_menvcfg_source_mask_fields, Hold.
  set (fiom := bv_bit value 0). set (stce := bv_bit value 63).
  lazymatch goal with
  | |- ?generated = _ => change (generated = ST.returnM (scalar_menvcfg_fields fiom stce))
  end.
  clearbody fiom. clearbody stce. clear value.
  f_equal. apply bv_eq.
  destruct old_fiom, old_stce, fiom, stce; reflexivity.
Qed.

Theorem source_csr_write_menvcfg_fiom_stce cs value :
  exists cs',
    csr_write cs PrivM scalar_menvcfg_addr value = Some cs' /\
    csr_menvcfg cs' = bv_and value menvcfg_writable_mask /\
    scalar_menvcfg_fiom_stce_only (csr_menvcfg cs').
Proof.
  assert (Hw : exists cs', csr_write cs PrivM scalar_menvcfg_addr value = Some cs' /\
    csr_menvcfg cs' = bv_and value menvcfg_writable_mask) by (eexists; split; reflexivity).
  destruct Hw as (cs' & Hwrite & Hresult).
  exists cs'. split; [exact Hwrite |]. split; [exact Hresult |].
  rewrite Hresult, scalar_menvcfg_source_mask_fields.
  exists (bv_bit value 0), (bv_bit value 63). reflexivity.
Qed.

Theorem sail_write_menvcfg_fiom_stce_exact fallback s value :
  scalar_menvcfg_fiom_stce_only (ST.register_lookup scalar_menvcfg_reg s) ->
  let new := bv_and value menvcfg_writable_mask in
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR scalar_menvcfg_addr value) s (@Values.Ok word64 unit new)
    (ST.register_set scalar_menvcfg_reg new s) tr.
Proof.
  intros Hold new.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg scalar_menvcfg_reg) (fun old =>
      ST.Defs.bind (Sail.legalize_menvcfg old value) (fun selected =>
        ST.Defs.bind (ST.Defs.write_reg scalar_menvcfg_reg selected) (fun _ =>
          ST.Defs.bind (ST.Defs.read_reg scalar_menvcfg_reg)
            (fun result => ST.returnM (@Values.Ok word64 unit result))))))
    s (@Values.Ok word64 unit new) (ST.register_set scalar_menvcfg_reg new s) tr).
  destruct (SailPostlude.sail_read_reg_runs fallback s scalar_menvcfg_reg) as [to Ho].
  destruct (SailIrqUpdate.write_reg_runs fallback s scalar_menvcfg_reg new) as [tw Hw].
  destruct (SailPostlude.sail_read_reg_runs fallback (ST.register_set scalar_menvcfg_reg new s)
    scalar_menvcfg_reg) as [tr Hr].
  rewrite register_lookup_set_same in Hr.
  exists (to ++ [] ++ tw ++ tr ++ [])%list.
  eapply sail_run_bind; [exact Ho |].
  cbn beta. rewrite sail_legalize_menvcfg_fiom_stce_agrees by exact Hold.
  eapply sail_run_bind; [exact (@SailRunRet _ (with_registers fallback) word64 new s) |].
  cbn beta. eapply sail_run_bind; [exact Hw |].
  cbn beta. eapply sail_run_bind; [exact Hr | constructor].
Qed.
