(** * Recover a base conditional branch from typed retirement *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SailRunDeterminism SeqMacroOutcome BoundaryOutcomeAgreement
  MacroSchedule ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRetiredBaseFetch ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBranchRawDecode DecodeEquiv_Branch ExecEquiv_Branch UpperBranchComposition ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBranch.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ObservedBranch.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).
Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_base_branch_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys -> boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s mem waiting trace HRetired /\
    exists info raw,
      let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = raw /\
      bv_extract 0 7 raw = Z_to_bv 7 0x63 /\
      exists op rs1 rs2 imm, decode32 raw = Some (I_Branch op rs1 rs2 imm).

Theorem scalar_exact_board_observed_base_branch_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_base_branch_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hrun)
    as (Hretired & info & raw & Htyped & Hcompressed & Hbits & Hopcode &
      op & rs1 & rs2 & imm & Hdecode).
  rewrite Hexit in Hretired, Htyped.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    info raw Hinvariant Hfixed Hretired Htyped Hcompressed Hbits)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & Hfetch_success).
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof Hmatching as Hmatching_parts.
  destruct Hmatching_parts as (Hfetch & Hbus & Hagree & Hcanonical & Hhart & Hcache & Hframe).
  destruct (scalar_branch_raw_decode raw op rs1 rs2 imm Hopcode Hdecode)
    as (sop & imm12 & Hencoding & Hop & Himm).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace Hboundary Hwait Hfixed Hretired) as Hnone.
  rewrite Hencoding in Hfetch, Hcanonical.
  set (imm_bv := bv_concat 13 imm12 (Z_to_bv 1 0)).
  set (taken := branch_taken h sop rs1 rs2).
  set (redirect := if taken then Some (branch_target h imm_bv) else None).
  set (next_pc := match redirect with Some target => target | None => bv_add_Z (hart_pc h) 4 end).
  set (h_final := set_sbuf (retire_to (set_icache (set_tlb h tlb) ic) next_pc) []).
  set (sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys))).
  destruct (scalar_exact_board_branch_from_matched_fetch_with_controls 0x80000000
    sys h s (input_step_no i) sop imm12 rs1 rs2 tlb ic fetch_txns
    Hboundary Hwait Hnone Hfetch Hbus
    (ex_intro _ fetched (ex_intro _ t_fetch (conj Hcanonical (conj Hcache Hframe))))
    Hfetch_success)
    as (expected & expected_trace & Hsource & Hstep & Hobserved & Hclocked & Hexact & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hstep)
    as (Hwaiting & Hend & Hmemory & Htrace).
  subst waiting.
  rewrite vm_decode_branch in Hfetch.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) fetch_txns 4 (DecodeEquiv_Branch.encode_branch sop imm12 rs1 rs2)
    (Some (I_Branch (vm_bop sop) rs1 rs2 (sext64 imm_bv))) tlb ic (sys_ram sys)
    ltac:(lia) Hcoherent Hfetch Hbus) as [Hicache _].
  pose proof Hclocked as Hsteps.
  destruct Hsteps as [[Hschedule _ _] _].
  assert (Hreach_final : clos_refl_trans SysState
    (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys_final).
  { eapply rt_trans; [exact Hreach|].
    apply scalar_exact_board_silent_steps_reachable. exact Hschedule. }
  assert (Hnext : boundary sys_final h_final expected).
  { unfold boundary. split; [exact Hreach_final|]. split; [exact Hicache|]. exact Hexact. }
  exists sys_final, h_final, (mkHartMacroObservation HRetired fetch_txns).
  split.
  - rewrite Hmemory. unfold board_memory, sys_final. reflexivity.
  - constructor.
    + unfold sys_final. exact Hsource.
    + rewrite Hexit, Htrace. exact Hobserved.
    + rewrite Hend. exact Hclocked.
    + rewrite Hend. exact Hnext.
    + rewrite Hend. exact Hcontrols.
Qed.

End ObservedBranch.
