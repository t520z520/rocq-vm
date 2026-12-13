(** * Admit actual observed high translation traps of split compressed LOADs to labelled RAM replay *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Operators_mwords.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ScalarAccessRvcOrdinaryLoadDecode ScalarAccessBoardExactPmaObservedCompressedSplitLoadHighTranslationTrap.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ObservedCompressedSplitLoadHighTranslationTrap.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_compressed_split_load_high_translation_trap_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists cause address execution info,
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause address) /\
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting (ST.Step_Execute (execution, info))) /\
      ST.instr_info_compressed info = true /\
      forall half fetch_txns tlb ic,
        ST.instr_info_instbits info = bv_zero_extend 32 half ->
        fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
        bus_txns_step bus fetch_txns (sys_ram sys) (sys_ram sys) ->
        scalar_exact_board_split_compressed_load_high_translation_route sys h half tlb.

Theorem scalar_exact_board_observed_compressed_split_load_high_translation_trap_is_framed i s mem :
  scalar_exact_board_observed_compressed_split_load_high_translation_trap_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit) sys h waiting final final_mem trace Hmem Hinvariant Hpmm Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (cause & address & execution & info & Hobserve & Htyped & Hcompressed & Hroute).
  subst mem.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  pose proof Hobserve as Hobserve_fixed.
  rewrite Hexit in Hobserve_fixed, Htyped.
  destruct (scalar_exact_board_reachable_observed_compressed_split_load_high_translation_traps
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    cause address execution info Hinvariant Hfixed Hobserve_fixed Htyped
    Hcompressed Hroute)
    as (half & fetch_txns & tlb & ic & first & walk_low & reads_low & walk_high & mid_tlb & exc &
      _ & _ & _ & _ & _ & _ & _ & _ & Hsource & Hclock & Hnext & _ & Hmemory & Hcontrols).
  set (encoding := rvc_ordinary_load_encoding half).
  set (va := bv_add (read_xreg h (rvc_load_base encoding))
    (sext64 (rvc_load_offset encoding))).
  set (va_high := @add_vec_int 64 va first).
  set (h_data := set_tlb (set_icache (set_tlb h tlb) ic) mid_tlb).
  set (htrap := apply_trap h_data false (exception_code exc) va_high).
  set (sys' := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  exists sys', htrap, cause, address, (fetch_txns ++ ((walk_low ++ reads_low) ++ walk_high)). split; [exact Hmemory|].
  constructor; assumption.
Qed.

Theorem scalar_exact_board_observed_compressed_split_load_high_translation_trap_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_compressed_split_load_high_translation_trap_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  destruct (scalar_exact_board_observed_compressed_split_load_high_translation_trap_is_framed
    i s (board_memory sys) Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hpmm Hrun)
    as (sys' & h' & cause & address & txns & Hmem & Hround).
  exists sys', h', (mkHartMacroObservation (HTrap false cause address) txns).
  exact (conj Hmem Hround).
Qed.

End ObservedCompressedSplitLoadHighTranslationTrap.
