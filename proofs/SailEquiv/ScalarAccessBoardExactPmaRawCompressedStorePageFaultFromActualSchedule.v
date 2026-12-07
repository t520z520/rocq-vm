(** * Select the virtual range of an actual compressed STORE page fault *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessRvcOrdinaryStoreDecode
  ScalarAccessBoardExactPmaCompressedSplitStoreLowTranslationTrap
  ScalarAccessBoardExactPmaObservedCompressedTrapFetch
  ScalarAccessBoardExactPmaRawCompressedSplitStorePageFaultSchedule
  ScalarAccessBoardExactPmaRawCompressedSingletonStoreTranslationTrapSchedule
  ScalarAccessBoardExactPmaRawCompressedSplitStorePageFaultFromActualSchedule
  ScalarAccessBoardExactPmaRawCompressedSingletonStorePageFaultFromActualSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Definition compressed_store_split h (half : word16) :=
  let encoding := rvc_ordinary_store_encoding half in
  let va := bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding)) in
  scalar_compressed_store_split_start h va (rvc_store_width encoding).

Definition scalar_exact_board_compressed_store_page_fault_ram_geometry sys h half tlb ic : Prop :=
  match compressed_store_split h half with
  | Some _ => scalar_exact_board_compressed_split_store_page_fault_ram_geometry sys h half tlb ic
  | None => scalar_exact_board_compressed_singleton_store_page_fault_ram_geometry sys h half tlb
  end.

Section ObservedCompressedStorePageFault.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_compressed_store_page_fault_from_actual_ram_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists address execution info,
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false (exception_code ExcStorePageFault) address) /\
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting (ST.Step_Execute (execution, info))) /\
      ST.instr_info_compressed info = true /\
      forall half fetch_txns tlb ic,
        ST.instr_info_instbits info = bv_zero_extend 32 half ->
        fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
        bus_txns_step bus fetch_txns (sys_ram sys) (sys_ram sys) ->
        scalar_exact_board_compressed_store_page_fault_ram_geometry sys h half tlb ic.

Theorem scalar_exact_board_observed_compressed_store_page_fault_from_actual_ram_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_compressed_store_page_fault_from_actual_ram_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  specialize (Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hrun).
  destruct Hadmit as (address & execution & info & Hobserve & Htyped & Hcompressed & Hpolicy).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  pose proof Hobserve as Hobserve_fixed.
  pose proof Htyped as Htyped_fixed.
  rewrite Hexit in Hobserve_fixed, Htyped_fixed.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    (exception_code ExcStorePageFault) address execution info
    Hinvariant Hfixed Hobserve_fixed Htyped_fixed Hcompressed)
    as (_ & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & _).
  assert (Hsame_half : forall candidate : word16,
    ST.instr_info_instbits info = bv_zero_extend 32 candidate -> half = candidate).
  { intros candidate Hcandidate. apply bv_eq.
    rewrite Hbits in Hcandidate. apply (f_equal bv_unsigned) in Hcandidate.
    now rewrite !bv_zero_extend_unsigned in Hcandidate by (change (16 <= 32)%N; lia). }
  destruct (compressed_store_split h half) as [first|] eqn:Hsplit.
  - assert (Hobservation : scalar_exact_board_observed_compressed_split_store_page_fault_from_actual_ram_observation
        i s (board_memory sys) sys h waiting trace).
    { exists address, execution, info.
      refine (conj Hobserve (conj Htyped (conj Hcompressed _))).
      intros candidate txns cache icache Hcandidate Hfetch Hbus.
      pose proof (Hsame_half candidate Hcandidate) as Hequal. subst candidate.
      specialize (Hpolicy half txns cache icache Hcandidate Hfetch Hbus).
      unfold scalar_exact_board_compressed_store_page_fault_ram_geometry in Hpolicy.
      now rewrite Hsplit in Hpolicy. }
    pose proof (scalar_exact_board_observed_compressed_split_store_page_fault_from_actual_ram_admits_source_run
      initial_ram disk sectors i s sys h waiting final final_mem trace
      Hexit Htick Hinvariant Hrun Hobservation) as Hsource.
    destruct (scalar_exact_board_observed_compressed_split_store_page_fault_ram_is_framed_run
      initial_ram disk sectors i s sys h waiting final final_mem trace
      Hexit Htick Hinvariant Hpmm Hrun Hsource)
      as (sys' & h' & cause & target & txns & Hmem & Hround).
    exists sys', h', (mkHartMacroObservation (HTrap false cause target) txns).
    exact (conj Hmem Hround).
  - assert (Hobservation : scalar_exact_board_observed_compressed_singleton_store_page_fault_from_actual_ram_observation
        i s (board_memory sys) sys h waiting trace).
    { exists address, execution, info.
      refine (conj Hobserve (conj Htyped (conj Hcompressed _))).
      intros candidate txns cache icache Hcandidate Hfetch Hbus.
      pose proof (Hsame_half candidate Hcandidate) as Hequal. subst candidate.
      specialize (Hpolicy half txns cache icache Hcandidate Hfetch Hbus).
      unfold scalar_exact_board_compressed_store_page_fault_ram_geometry in Hpolicy.
      now rewrite Hsplit in Hpolicy. }
    pose proof (scalar_exact_board_observed_compressed_singleton_store_page_fault_from_actual_ram_admissible_run
      initial_ram disk sectors i s sys h waiting final final_mem trace
      Hexit Htick Hinvariant Hrun Hobservation) as Hsource.
    destruct (scalar_exact_board_observed_compressed_singleton_store_translation_trap_is_framed_run
      initial_ram disk sectors i s sys h waiting final final_mem trace
      Hexit Htick Hinvariant Hpmm Hrun Hsource)
      as (sys' & h' & cause & target & txns & Hmem & Hround).
    exists sys', h', (mkHartMacroObservation (HTrap false cause target) txns).
    exact (conj Hmem Hround).
Qed.


Theorem scalar_exact_board_observed_compressed_store_page_fault_admits_split i s mem :
  scalar_exact_board_observed_compressed_split_store_page_fault_from_actual_ram_input
    initial_ram disk sectors i s mem ->
  scalar_exact_board_observed_compressed_store_page_fault_from_actual_ram_input i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  refine (conj Hexit (conj Htick _)).
  intros sys h waiting final final_mem trace Hmem Hinvariant Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (address & execution & info & Hobserve & Htyped & Hcompressed & Hpolicy).
  exists address, execution, info.
  refine (conj Hobserve (conj Htyped (conj Hcompressed _))).
  intros half txns tlb ic Hbits Hfetch Hbus.
  pose proof (Hpolicy half txns tlb ic Hbits Hfetch Hbus) as Hgeometry.
  pose proof Hgeometry as (_ & first & Hsplit & _).
  change (compressed_store_split h half = Some first) in Hsplit.
  unfold scalar_exact_board_compressed_store_page_fault_ram_geometry.
  now rewrite Hsplit.
Qed.

Local Lemma scalar_store_singleton_range_excludes_split h va w :
  let cs := hart_csr h in
  let paged := translation_active cs (effective_priv cs (hart_priv h) AccStore) in
  scalar_virtual_ranges paged va w = [(va, width_bytes w)] ->
  scalar_compressed_store_split_start h va w = None.
Proof.
  cbn beta zeta.
  unfold scalar_virtual_ranges, scalar_compressed_store_split_start, width_bytes_Z.
  cbn beta zeta.
  set (paged := translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccStore)).
  destruct (paged && (4096 - bv_unsigned va mod 4096 <? Z.of_nat (width_bytes w)))%bool;
    [discriminate|].
  now destruct (is_aligned va w).
Qed.

Theorem scalar_exact_board_observed_compressed_store_page_fault_admits_singleton i s mem :
  scalar_exact_board_observed_compressed_singleton_store_page_fault_from_actual_ram_input
    initial_ram disk sectors i s mem ->
  scalar_exact_board_observed_compressed_store_page_fault_from_actual_ram_input i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  refine (conj Hexit (conj Htick _)).
  intros sys h waiting final final_mem trace Hmem Hinvariant Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (address & execution & info & Hobserve & Htyped & Hcompressed & Hpolicy).
  exists address, execution, info.
  refine (conj Hobserve (conj Htyped (conj Hcompressed _))).
  intros half txns tlb ic Hbits Hfetch Hbus.
  pose proof (Hpolicy half txns tlb ic Hbits Hfetch Hbus) as Hgeometry.
  pose proof Hgeometry as (_ & _ & Hranges & _).
  unfold scalar_exact_board_compressed_store_page_fault_ram_geometry, compressed_store_split.
  rewrite (scalar_store_singleton_range_excludes_split h _ _ Hranges).
  exact Hgeometry.
Qed.

End ObservedCompressedStorePageFault.
