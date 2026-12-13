(** * Low and high instruction fetches on separate translated halves *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus PCBridge ClockBridge SailFetchControl JumpAlignment FetchWordAgreement
  ScalarAccessPmaRangeComposition RvcDecode RvcFetchPhysical2.

Import ListNotations.
Open Scope Z_scope.

Local Ltac scalar_fetch_reject_extra :=
  intros T e st; destruct st as [registers memory]; reflexivity.

Local Ltac scalar_fetch_one_reg :=
  eapply run_lift_then_catch;
    [scalar_fetch_reject_extra | econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Local Ltac scalar_fetch_prefix_reg :=
  eapply run_lift_then_catch3;
    [scalar_fetch_reject_extra | econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Theorem sail_scalar_fetch_halfword_base board mem s low_regs final lo
    (high : @ST.FetchBytes_Result 2) t_low t_high :
  let pc := sail_pc s in
  let handle := sail_scalar_physical_effects board in
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 lo = Z_to_bv 2 3 ->
  ST.register_lookup sail_pc_reg low_regs = pc ->
  sail_run handle (Sail.fetch_bytes pc pc 2)
    (s, mem) (ST.FetchBytes_Success (width := 2) lo) (low_regs, mem) t_low ->
  sail_run handle (Sail.fetch_bytes pc (@add_vec_int 64 pc 2) 2)
    (low_regs, mem) high (final, mem) t_high ->
  exists tr, sail_run handle (Sail.fetch tt) (s, mem)
    (match high with
     | ST.FetchBytes_Success hi => ST.F_Base (bv_concat 32 hi lo)
     | ST.FetchBytes_Exception context => ST.F_Error context
     | ST.FetchBytes_Ext_Error ext => ST.F_Ext_Error ext
     end) (final, mem) tr.
Proof.
  intros pc handle Hrem Hcm Hbase Hpc Hlo Hhi.
  destruct (RvcFetchPhysical2.mod4_two_low_bits pc Hrem) as (_ & Hb0 & Hb1 & Halign).
  destruct (sail_zca_check_runs reject_effects s Hcm) as (tz & Hz).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hz) as Hzca.
  unfold pc, sail_pc, sail_pc_reg in *.
  unfold Sail.fetch. cbn [Sail.get_config_rvfi].
  eexists.
  scalar_fetch_one_reg. scalar_fetch_one_reg.
  cbn [Sail.ext_fetch_check_pc]. rewrite mr_seq_return.
  unfold ST.Defs.or_boolM, ST.Defs.and_boolM.
  scalar_fetch_prefix_reg. rewrite Hb0, mr_bind_return.
  cbn beta iota zeta.
  scalar_fetch_prefix_reg. rewrite Hb1, mr_bind_return.
  cbn beta iota zeta.
  eapply run_lift_then_catch2; [scalar_fetch_reject_extra | exact Hzca |].
  cbn beta iota zeta. change (sail_riscv_types.not true) with false.
  rewrite mr_bind_return.
  cbn beta iota zeta.
  scalar_fetch_prefix_reg. rewrite Halign, mr_bind_return.
  cbn beta iota zeta.
  scalar_fetch_one_reg. scalar_fetch_one_reg.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hlo |].
  cbn beta iota zeta.
  assert (Hrvc : sail_run handle (Sail.isRVC lo) (low_regs, mem) false (low_regs, mem) []).
  { rewrite (sail_isRVC_base_word lo Hbase). constructor. }
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hrvc |].
  cbn beta iota zeta.
  scalar_fetch_one_reg. scalar_fetch_one_reg.
  rewrite Hpc.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hhi |].
  destruct high; constructor.
Qed.
