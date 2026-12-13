(** * Cold-reset actual Sail FENCE.I retirement from the decoded word *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast Decode Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge TryStepSuccess HartStateEquiv
  BareFetch BoundaryOutcomeAgreement IrqEquivUpdateFull ScalarAccessBoardExactPmaTranslationReflect
  PCBridge ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardFenceIRawMacro
  ScalarAccessBoardFenceIRawNonCompressed
  ScalarAccessExactBoardResetAlignedFetchSlot16
  ScalarAccessExactBoardResetDispatchSlot16.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Lemma scalar_fencei_sail_success_pc sampled :
  sail_pc (tick_clock_state (successful_try_step_state
    (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)))) =
  bv_add_Z (sail_pc sampled) 4.
Proof.
  assert (Hinc : @add_vec_int 64 (sail_pc sampled) 4 = bv_add_Z (sail_pc sampled) 4).
  { change (bv_add (sail_pc sampled) (Z_to_bv 64 4) = bv_add_Z (sail_pc sampled) 4).
    apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity. }
  change (ST.register_lookup sail_pc_reg
    (tick_clock_state (successful_try_step_state
      (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)))) =
      bv_add_Z (sail_pc sampled) 4).
  rewrite tick_clock_lookup_other by reflexivity.
  unfold successful_try_step_state.
  rewrite SailPostlude.sail_postlude_dispatch_preserves_pc.
  rewrite retire_counter_lookup_other by reflexivity.
  change (sail_pc (put_sail_pc (put_sail_nextpc sampled
      (@add_vec_int 64 (sail_pc sampled) 4))
      (sail_nextpc (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)))) =
      bv_add_Z (sail_pc sampled) 4).
  rewrite sail_pc_put_pc, sail_nextpc_put_nextpc.
  exact Hinc.
Qed.

Theorem scalar_exact_board_reset_fencei_sail_retired ram disk sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let raw := ram_word32 ram (hart_pc h) in
  let irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state irq in
  decode32 raw = Some I_FenceI ->
  exists trace,
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false
      (tick_clock_state (successful_try_step_state
        (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)))) mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) 0 false
      s mem false trace HRetired /\
    sail_pc (tick_clock_state (successful_try_step_state
      (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)))) =
        bv_add_Z (hart_pc h) 4.
Proof.
  intros board sys h s mem raw irq sampled Hdecode.
  pose proof (scalar_fencei_decode_is_not_rvc raw Hdecode) as Hnoncompressed.
  destruct (scalar_exact_board_reset_aligned_fetch_safe_run ram disk sectors Hnoncompressed)
    as (tf & Hfetch & _).
  destruct (scalar_exact_board_reset_slot16_dispatch_phases ram disk sectors)
    as (ti & td & treenter & Hupdate & _ & Hactive_irq & _ & Hdispatch & _ & Hreenter).
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors
    ltac:(lia)) as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s 0 false Hboundary)
    as (_ & _ & _ & Hsample & _ & _ & _ & _).
  assert (Hpriv : ST.register_lookup sail_priv_reg sampled = ST.Machine).
  { exact (R_hart_privilege h sampled Hsample). }
  assert (Hinitial : ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt).
  { exact (R_hart_active h s (scalar_exact_boundary_hart _ _ _ _ Hboundary) eq_refl). }
  assert (Hactive : ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt).
  { exact Hactive_irq. }
  assert (Hbody : ST.register_lookup SailPostlude.sail_hart_state_reg
      (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)) = ST.HART_ACTIVE tt).
  { unfold put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    exact (R_hart_active h sampled Hsample eq_refl). }
  assert (Htrigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg
      (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)) = None).
  { unfold put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    exact (R_hart_no_trigger_index h sampled Hsample). }
  assert (Hdispatch' : sail_run (sail_scalar_physical_effects board)
      (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) td).
  { rewrite Hpriv. exact Hdispatch. }
  assert (Hreenter' : sail_run (sail_scalar_physical_effects board)
      (Sail.prevent_reentrance ST.TA_Breakpoint
        (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) false (sampled, mem) treenter).
  { rewrite Hpriv. exact Hreenter. }
  destruct (sail_scalar_macro_retired_fencei_raw board 0 false s irq mem raw sampled
    false ti td treenter tf Hdecode Hinitial Hupdate Hactive Hdispatch' Hreenter'
    Hfetch (R_hart_no_landing_pad h sampled Hsample) Hbody Htrigger)
    as (trace & Hrun & Hretired).
  exists trace. split; [exact Hrun|]. split; [exact Hretired|].
  pose proof (R_hart_pc h sampled Hsample) as Hpc.
  unfold R_pc in Hpc.
  rewrite scalar_fencei_sail_success_pc, <- Hpc. reflexivity.
Qed.
