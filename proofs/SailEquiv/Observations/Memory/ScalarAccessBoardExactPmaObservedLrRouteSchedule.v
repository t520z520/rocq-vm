(** * Give aligned LR an exact retirement label from the actual typed outcome *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Decode Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule LrScEquiv
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBaseAluSchedule
  ScalarAccessBoardExactPmaObservedLr ScalarAccessBoardExactPmaObservedLrRoute
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessAtomicDecodeOpcode.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ExactObservedLr.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_aligned_lr_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info aw aq rl rd rs1,
      let raw := ST.instr_info_instbits info in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      decode32 raw = Some (I_LR aw aq rl rd rs1) /\
      is_aligned (read_xreg h rs1) (atomic_width_to_access aw) = true.

Theorem scalar_exact_board_observed_aligned_lr_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_aligned_lr_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hrun)
    as (info & aw & aq & rl & rd & rs1 & Htyped & Hcompressed & Hdecode & Halign).
  pose proof (scalar_decoded_lr_opcode _ _ _ _ _ _ Hdecode) as Hop.
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite <- Hactive in Htyped.
  pose proof (conj Hinvariant Hpmm : scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s)
    as Hboard.
  destruct (scalar_exact_board_reachable_observed_aligned_lr_route
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    info aw aq rl rd rs1 Hboard Hfixed Hretired Htyped Hcompressed Hop Hdecode Halign)
    as (Hwait & fetch_txns & fetch_tlb & ic & fetched & t_fetch & Hmatch & Hsafe & Hroute).
  destruct (scalar_exact_board_reachable_observed_lr_from_served_fetch
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    (ST.instr_info_instbits info) aw aq rl rd rs1 fetch_txns fetch_tlb ic fetched t_fetch
    Hboard Hfixed Hretired Hwait Hop Hdecode Hmatch Hsafe Hroute)
    as (walk & pa & tlb_data & Hlabel & _ & _ & Hclock & Hnext & _ & Hmemory & Hcontrols).
  set (w := atomic_width_to_access aw).
  set (rdata := sail_lr_load_value (sys_ram sys) pa w).
  set (writeback := write_xreg
    (set_reservation (set_icache (set_tlb h tlb_data) ic) (Some pa)) rd (vm_lr_return aw rdata)).
  set (retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys))).
  exists sys', retired, (mkHartMacroObservation HRetired (fetch_txns ++ (walk ++ [(BusLoad pa w RData, BusOk rdata)]))).
  split; [exact Hmemory|].
  constructor; [exact Hlabel| |exact Hclock|exact Hnext|exact Hcontrols].
  now rewrite Hexit.
Qed.

End ExactObservedLr.
