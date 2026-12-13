(** * Replay the actual compressed breakpoint trap from its typed observation *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome SailPhysicalBus
  SailScalarPhysicalBus SailBoardInputs SailPostlude MacroSchedule ICacheBoundary
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaObservedCompressedTrapFetch
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaSoftwareTrap
  ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessSourceBoardMacro
  EcallEbreakEquiv_RvcActiveMacro.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition breakpoint_outcome h := HTrap false (exception_code ExcBreakpoint) (hart_pc h).

Theorem scalar_exact_board_reachable_observed_compressed_breakpoint `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace
    fault_priv context fault_pc info :
  let mem := board_memory sys in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting
      (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) ->
  ST.instr_info_compressed info = true ->
  ST.instr_info_instbits info = zext32 c_ebreak_half ->
  waiting = false /\ sail_exception_outcome context = breakpoint_outcome h /\
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (breakpoint_outcome h) /\
  exists txns tlb ic,
    let htrap := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code ExcBreakpoint) (hart_pc h) in
    let sys' := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys)) in
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation (breakpoint_outcome h) txns) htrap (sys_ram sys) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' htrap final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' htrap final /\
    final_mem = board_memory sys' /\ scalar_board_controls_preserved s final.
Proof.
  intros mem initial Hinvariant Hactual Htyped Hcompressed Hbits.
  set (trap := ST.ExceptionContext_trap context).
  set (cause := uint (Sail.exceptionType_bits_forwards trap)).
  set (tval := Sail.tval (Sail.xtval_exception_value trap (ST.ExceptionContext_excinfo context))).
  assert (Hlabel : sail_macro_observes_hart_outcome handle step_no false
    s mem waiting trace (HTrap false cause tval)).
  { eexists. exact (conj Htyped eq_refl). }
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause tval
    (ST.Trap (fault_priv, context, fault_pc)) info Hinvariant Hactual Hlabel Htyped Hcompressed)
    as (Hwait & half & txns & tlb & ic & fetched & tf & Hhalf & Hmatching & Hsafe).
  assert (Hword : half = c_ebreak_half).
  { apply bv_eq. pose proof (f_equal (fun w : word32 => bv_unsigned w) (eq_trans (eq_sym Hhalf) Hbits)) as Hvalue.
    unfold zext32 in Hvalue.
    now rewrite !bv_zero_extend_unsigned in Hvalue by (change (16 <= 32)%N; lia). }
  subst half.
  destruct Hinvariant as (Hreach & Hcache & Hboundary).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no
    waiting final final_mem trace cause tval Hboundary Hwait Hactual Hlabel) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (_ & _ & _ & _ & _ & Hepc & Hsd & Hmachine & Hvec & _).
  assert (Hdecode : decode16 c_ebreak_half = Some I_EBreak) by (vm_compute; reflexivity).
  rewrite Hdecode in Hmatching.
  pose proof Hmatching as (Hsource_fetch & Hbus & _).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 2 (zext32 c_ebreak_half) (Some I_EBreak) tlb ic
    (sys_ram sys) ltac:(lia) Hcache Hsource_fetch Hbus) as [Hicache _].
  destruct (scalar_exact_board_software_trap_from_matched_fetch_with_controls
    sys h s step_no ScalarExactCEbreak txns tlb ic fetched tf Hboundary Hwait Hnone Hepc Hsd
    (fun _ => Hmachine) (Hvec (exception_code ExcBreakpoint)) Hmatching Hsafe)
    as (expected & expected_trace & Hsource & Hrun & Hobserve & Hclock & Hboundary' & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (Hwaiting & Hend & Hmem & Htrace).
  subst expected expected_trace.
  assert (Hobserved : sail_macro_observes_hart_outcome handle step_no false
    s mem waiting trace (breakpoint_outcome h)) by now rewrite Hwaiting.
  pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hlabel Hobserved) as Hcontext.
  split; [exact Hwaiting|]. split; [exact Hcontext|]. split; [exact Hobserved|].
  exists txns, tlb, ic. split; [exact Hsource|]. split; [exact Hclock|].
  split; [|exact (conj Hmem Hcontrols)].
  split.
  - eapply rt_trans; [exact Hreach|]. apply scalar_exact_board_silent_steps_reachable.
    exact (scalar_macro_execution_schedule _ _ _ _ _ _ _ _
      (scalar_clocked_macro_execution _ _ _ _ _ _ _ _ Hclock)).
  - split; [|exact Hboundary'].
    change (icache_byte_matches_ram (sys_ram sys)
      (hart_icache (apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code ExcBreakpoint) (hart_pc h)))).
    unfold apply_trap, take_trap. cbn beta zeta. destruct (_ && _); exact Hicache.
Qed.

Definition scalar_exact_board_observed_compressed_breakpoint_input i s (mem : SailPhysicalMemory) : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists fault_priv context fault_pc info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = true /\ ST.instr_info_instbits info = zext32 c_ebreak_half.

Theorem scalar_exact_board_observed_compressed_breakpoint_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_compressed_breakpoint_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (fault_priv & context & fault_pc & info & Htyped & Hcompressed & Hbits).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  destruct (scalar_exact_board_reachable_observed_compressed_breakpoint initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace fault_priv context fault_pc info
    Hinvariant Hrun Htyped Hcompressed Hbits) as (_ & _ & Hlabel & txns & tlb & ic &
      Hsource & Hclock & Hnext & Hmem & Hcontrols).
  eexists _, _, (mkHartMacroObservation (breakpoint_outcome h) txns).
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (breakpoint_outcome h)). now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.
