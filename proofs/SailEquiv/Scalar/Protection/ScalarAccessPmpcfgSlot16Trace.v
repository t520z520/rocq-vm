(** * Packed PMP configuration CSR writes preserve the slot 16 guard at every event *)
From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  CsrEquiv_PlainRw PmpEquivTor Sv39EquivTlbFill ScalarAccessPmpcfgByte
  ScalarAccessPmpcfgRegisterWrite ScalarAccessPmpcfgCsrWrite
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Local Definition cfg_write_body base (v : word64) i (_ : unit) : ST.M unit :=
  if (base + i <? Sail.sys_pmp_usable_count) then
    ST.Defs.bind (ST.Defs.read_reg scalar_sail_pmpcfg_reg) (fun slots =>
      ST.Defs.bind (ST.Defs.read_reg scalar_sail_pmpcfg_reg) (fun old =>
        ST.Defs.bind (Sail.pmpWriteCfg (vec_access_dec old (base + i))
          (scalar_pmpcfg_register_input_byte v i)) (fun entry =>
            ST.Defs.write_reg scalar_sail_pmpcfg_reg (vec_update_dec slots (base + i) entry))))
  else ST.returnM tt.

Local Lemma cfg_write_slot16 (slots : vec (mword 8) 64) j value :
  0 <= j < 16 ->
  vec_access_dec (vec_update_dec slots j value) 16 = vec_access_dec slots 16.
Proof.
  intro Hj. rewrite sv39_vec_access_dec_update by lia.
  destruct (Z.eq_dec 16 j); [lia|reflexivity].
Qed.

Local Lemma cfg_write_entry_slot16 s base i value :
  0 <= base + i < 16 ->
  scalar_pmp_slot16_not_tor_locked s ->
  scalar_pmp_slot16_not_tor_locked (scalar_pmpcfg_register_write_entry s base i value).
Proof.
  intros Hi Hslot.
  unfold scalar_pmp_slot16_not_tor_locked, sail_pmpcfg in *.
  change (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) with scalar_sail_pmpcfg_reg in *.
  unfold scalar_pmpcfg_register_write_entry.
  rewrite register_lookup_set_same, cfg_write_slot16 by exact Hi. exact Hslot.
Qed.

Local Lemma cfg_write_body_safe fallback s base value i :
  0 <= base + i < 16 ->
  scalar_pmp_slot16_not_tor_locked s ->
  exists tr, sail_run (with_registers fallback) (cfg_write_body base value i tt)
    s tt (scalar_pmpcfg_register_write_entry s base i value) tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros Hi Hslot. unfold cfg_write_body.
  assert (Hactive : (base + i <? Sail.sys_pmp_usable_count) = true).
  { apply Z.ltb_lt. exact (proj2 Hi). }
  rewrite Hactive.
  unfold scalar_pmpcfg_register_write_entry.
  eexists. split.
  - econstructor; [reflexivity|]. cbn beta.
    econstructor; [reflexivity|]. cbn beta.
    rewrite sail_pmpcfg_write_byte_exact, bind_returnM_m.
    econstructor; [reflexivity|constructor].
  - repeat constructor. cbn [scalar_pmp_slot16_event_safe scalar_sail_pmpcfg_reg].
    rewrite cfg_write_slot16 by exact Hi. exact Hslot.
Qed.

Local Lemma cfg_write_loop_safe fallback base value count :
  0 <= base <= 8 ->
  forall s i, 0 <= i -> i + Z.of_nat count = 8 ->
  scalar_pmp_slot16_not_tor_locked s ->
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.foreach_ZM_up' i 7 1 count tt (cfg_write_body base value))
    s tt (scalar_pmpcfg_register_write_entries s base i value count) tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intro Hbase. induction count as [|count IH]; intros s i Hlo Hend Hslot.
  - assert (Hi : i = 8) by lia. subst i.
    exists []. split; constructor.
  - rewrite Nat2Z.inj_succ in Hend.
    assert (Hi : i <= 7) by lia.
    rewrite (ST.Defs.unroll_foreach_ZM_up' ST.exception unit i 7 1 count tt
      (cfg_write_body base value) Hi).
    cbn [ST.Defs.bind0 scalar_pmpcfg_register_write_entries].
    destruct (cfg_write_body_safe fallback s base value i ltac:(lia) Hslot) as (first & Hfirst & Hsafe).
    pose proof (cfg_write_entry_slot16 s base i value ltac:(lia) Hslot) as Hnext.
    destruct (IH _ (i + 1) ltac:(lia) ltac:(lia) Hnext) as (rest & Hrest & Hrestsafe).
    exists (first ++ rest). split.
    + exact (sail_run_bind _ _ _ _ _ _ _ _ _ _ Hfirst Hrest).
    + apply Forall_app. auto.
Qed.

Theorem sail_pmpWriteCfgReg_slot16_safe_trace fallback (second : bool) s value final trace :
  sail_run (with_registers fallback) (Sail.pmpWriteCfgReg (if second then 2 else 0) value)
    s tt final trace ->
  scalar_pmp_slot16_not_tor_locked s ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hrun Hslot.
  pose proof (cfg_write_loop_safe fallback (scalar_pmpcfg_register_base second) value 8
    ltac:(destruct second; cbn [scalar_pmpcfg_register_base]; lia) s 0 ltac:(lia) eq_refl Hslot)
    as (expected & Hexpected & Hsafe).
  assert (Hprogram : ST.Defs.foreach_ZM_up' 0 7 1 8 tt
      (cfg_write_body (scalar_pmpcfg_register_base second) value) =
      Sail.pmpWriteCfgReg (if second then 2 else 0) value)
    by (destruct second; reflexivity).
  rewrite Hprogram in Hexpected.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexpected) as (_ & _ & ->).
  exact Hsafe.
Qed.

Local Lemma cfg_read_safe fallback (second : bool) s :
  exists tr, sail_run (with_registers fallback) (Sail.pmpReadCfgReg (if second then 2 else 0))
    s (scalar_sail_pmpcfg_packed second s) s tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  assert (Hassert : forall msg,
      ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM (eq_refl true))
    by reflexivity.
  destruct second; unfold Sail.pmpReadCfgReg;
    [change (Z.eqb (Z.rem 2 2) 0) with true |
     change (Z.eqb (Z.rem 0 2) 0) with true].
  all: rewrite Hassert, bind_returnM_m.
  all: eexists; split;
    [do 8 (econstructor; [reflexivity|cbn beta]); constructor | repeat constructor].
Qed.

Theorem sail_pmpcfg_csr_write_slot16_safe_trace fallback (second : bool) s value output final trace :
  sail_run (with_registers fallback) (Sail.write_CSR (scalar_pmpcfg_csr_addr second) value)
    s output final trace ->
  scalar_pmp_slot16_not_tor_locked s ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hrun Hslot.
  set (changed := scalar_pmpcfg_register_write_state second s value).
  destruct (sail_pmpcfg_register_write_exact fallback second s value) as (tw & Hw).
  fold changed in Hw.
  pose proof (sail_pmpWriteCfgReg_slot16_safe_trace fallback second s value changed tw Hw Hslot)
    as Hsafe.
  destruct (cfg_read_safe fallback second changed) as (tr & Hr & Hreads).
  assert (Hprogram : Sail.write_CSR (scalar_pmpcfg_csr_addr second) value =
    ST.Defs.bind (ST.Defs.bind0 (Sail.pmpWriteCfgReg (if second then 2 else 0) value)
      (Sail.pmpReadCfgReg (if second then 2 else 0))) (fun readback =>
        ST.returnM (@Values.Ok word64 unit readback)))
    by (destruct second; reflexivity).
  rewrite Hprogram in Hrun.
  assert (Hexact : sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.bind0 (Sail.pmpWriteCfgReg (if second then 2 else 0) value)
      (Sail.pmpReadCfgReg (if second then 2 else 0))) (fun readback =>
        ST.returnM (@Values.Ok word64 unit readback)))
    s (@Values.Ok word64 unit (scalar_sail_pmpcfg_packed second changed)) changed
    ((tw ++ tr) ++ [])).
  { eapply sail_run_bind; [|constructor].
    unfold ST.Defs.bind0. eapply sail_run_bind; [exact Hw|exact Hr]. }
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexact) as (_ & _ & ->).
  rewrite app_nil_r. now apply Forall_app.
Qed.

Corollary sail_scalar_pmpcfg_csr_write_slot16_safe_trace board (second : bool)
    s mem value output final trace :
  sail_run (sail_scalar_physical_effects board)
    (Sail.write_CSR (scalar_pmpcfg_csr_addr second) value)
    (s, mem) output final trace ->
  scalar_pmp_slot16_not_tor_locked s ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hrun Hslot.
  destruct (sail_pmpcfg_csr_write_exact reject_effects second s value) as (expected & Hexpected).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexpected) as Hphysical.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hphysical) as (_ & _ & ->).
  eapply sail_pmpcfg_csr_write_slot16_safe_trace; eassumption.
Qed.
