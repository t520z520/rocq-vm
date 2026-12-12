(** Recover binary FP replay from an observed Sail retirement. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull FenceEquiv MacroSchedule ICacheBoundary SeqMacroOutcome
  BoundaryOutcomeAgreement ScalarAccessFpBinaryDecode ScalarAccessFpBinaryState
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaFpWrite ScalarAccessBoardExactPmaFpBinary
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardControls SailRunDeterminism
  ScalarAccessBoardExactPmaFpBinaryOutcome ScalarAccessBoardExactPmaBaseAluSchedule
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaFetchCoherence SailMacroOutcome.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_observed_fp_binary_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fmt op rm_in rm rd rs1 rs2,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = encode_fp_binary fmt op rm_in rd rs1 rs2 /\
      resolve_rm (Sail.encdec_rounding_mode_forwards rm_in)
        (ST.register_lookup (ST.R_bitvector_32 ST.fcsr) s) = Some rm.

Theorem scalar_exact_board_observed_fp_binary_outcome_matcher
    initial_ram disk sectors :
  @scalar_exact_board_ram_outcome_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_fp_binary_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ (Hexit & Htick & Hfs & Hadmit) Hrun.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  destruct (Hadmit waiting final final_mem trace Hrun)
    as (info & fmt & op & rm_in & rm & rd & rs1 & rs2 & Htyped & Hcompressed & Hbits & Hrm).
  pose proof (R_hart_fcsr _ _ Hhart) as Hfcsr. unfold R_fcsr in Hfcsr.
  rewrite Hfcsr in Hrm.
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite <- Hactive in Htyped.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info
    (encode_fp_binary fmt op rm_in rd rs1 rs2) Hinvariant Hfixed Hretired Htyped Hcompressed Hbits)
    as (Hwait & txns & tlb & ic & fetched & t_fetch & Hmatch & Hsafe).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace Hboundary Hwait Hfixed Hretired) as Hnone.
  assert (Hcompat : @scalar_exact_fp_binary_compatible SailFloatOps h fmt op rm_in rd rs1 rs2)
    by reflexivity.
  destruct (scalar_exact_board_fp_binary_from_matched_fetch_with_controls
    sys h s (input_step_no i) fmt op rm_in rm rd rs1 rs2 tlb ic txns fetched t_fetch
    Hboundary Hwait Hnone Hfs Hrm Hcompat Hmatch Hsafe)
    as (flags & value & paired & paired_trace & _ & Hlabel & Hpaired & Hobserve & Hclocked & Hexact & Hcontrols).
  set (h' := set_sbuf (retire_to
    (scalar_fp_binary_source_body (set_icache (set_tlb h tlb) ic) rd value flags)
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hpaired)
    as (-> & -> & -> & ->).
  exists sys', h', (mkHartMacroObservation HRetired txns).
  split; [reflexivity|]. constructor.
  - exact Hlabel.
  - now rewrite Hexit.
  - exact Hclocked.
  - split.
    + destruct Hclocked as [[Hpath _ _] _].
      eapply rt_trans; [exact Hreach|].
      now apply scalar_exact_board_silent_steps_reachable.
    + split; [|exact Hexact].
      destruct Hmatch as (Hsource & Hbus & _).
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
      apply (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
        (sys_ram sys) txns 4 (encode_fp_binary fmt op rm_in rd rs1 rs2)
        (decode32 (encode_fp_binary fmt op rm_in rd rs1 rs2)) tlb ic
        (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus)).
  - exact Hcontrols.
Qed.
