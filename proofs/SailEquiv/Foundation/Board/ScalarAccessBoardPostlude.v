(** * Board device state at the end of a successful RAM instruction *)
From Stdlib Require Import ZArith Lia.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT SailInterruptGenerator.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge
  TryStepSuccess SailBoardInputs ClintEquiv_Profile SailIrqUpdate SigEquiv
  XRegBridge ScalarAccessLoadState ScalarAccessBoardScalarSetup FenceEquiv IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Lemma successful_try_step_state_lookup_other r s :
  ST.register_beq r sail_pc_reg = false ->
  ST.register_beq r sail_minstret_reg = false ->
  ST.register_beq r SailPostlude.sail_written_event_index_reg = false ->
  ST.register_lookup r (successful_try_step_state s) = ST.register_lookup r s.
Proof.
  intros Hpc Hcounter Hevent. unfold successful_try_step_state, put_sail_pc.
  now rewrite SailPostlude.sail_postlude_dispatch_lookup_other, retire_counter_lookup_other,
    register_lookup_set_other.
Qed.

Lemma scalar_successful_postlude_preserves_board_devices sys s :
  R_sail_board_devices sys s ->
  R_sail_board_devices sys (successful_try_step_state s).
Proof.
  intros [[Hmsip Hcmp Htime] Hsignals]. constructor.
  - constructor; now rewrite successful_try_step_state_lookup_other by reflexivity.
  - unfold R_sail_sig in *. now rewrite !successful_try_step_state_lookup_other by reflexivity.
Qed.

Theorem scalar_successful_postlude_ticks_board_devices sys s harts rom ram :
  R_sail_board_devices sys s ->
  R_sail_board_devices
    (BuildSysState harts rom ram (clint_tick (sys_clint sys))
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))
    (tick_clock_state (successful_try_step_state s)).
Proof.
  intro Hdevices.
  destruct (scalar_successful_postlude_preserves_board_devices _ _ Hdevices) as [Hclint Hsig].
  constructor.
  - now apply clint_clock_tick_preserves_R_hart_zero.
  - unfold R_sail_sig in *. now rewrite !tick_clock_lookup_other by reflexivity.
Qed.

Lemma scalar_fetch_data_preserves_board_devices sys s fetched translated :
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state (sail_mip_before_callback s))) ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated =
    ST.register_lookup r (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4))) ->
  R_sail_board_devices sys s ->
  R_sail_board_devices sys translated.
Proof.
  intros Hfetch Htranslate [[Hmsip Hcmp Htime] Hsignals].
  pose proof (scalar_board_data_register_frame s fetched translated) as Hframe.
  constructor.
  - constructor; rewrite (Hframe _ Hfetch Htranslate) by (reflexivity || discriminate); assumption.
  - unfold R_sail_sig in *. now rewrite !(Hframe _ Hfetch Htranslate) by (reflexivity || discriminate).
Qed.

Lemma scalar_ram_load_wb_preserves_board_devices sys s rd value :
  R_sail_board_devices sys s ->
  R_sail_board_devices sys (sail_xwrite s rd value).
Proof.
  intros [[Hmsip Hcmp Htime] Hsignals]. constructor.
  - constructor.
    + rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate). exact Hmsip.
    + unfold r_mtimecmp. rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia). exact Hcmp.
    + unfold sail_mtime_reg. rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia). exact Htime.
  - unfold R_sail_sig in *. now rewrite !sail_xwrite_lookup_other_bucket by (intros; discriminate).
Qed.
