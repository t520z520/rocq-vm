(** * Replay a compressed STORE page fault directly from the actual typed run *)
From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Operators_mwords.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ScalarAccessRvcOrdinaryStoreDecode ScalarAccessRvcOrdinaryStoreDecodeInverse
  ScalarAccessBoardExactPmaObservedCompressedSplitStoreHighTranslationTrap
  ScalarAccessBoardExactPmaObservedCompressedSplitStoreLowTranslationTrap
  ScalarAccessBoardExactPmaCompressedSplitStoreLowTranslationTrap
  ScalarAccessBoardExactPmaRawCompressedSplitStorePageFaultSchedule
  ScalarAccessBoardExactPmaObservedCompressedSplitStorePageFaultFromActual
  ScalarAccessBoardExactPmaObservedCompressedTrapFetch
  ScalarAccessBoardExactPmaCompressedFetchResultUnique.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ObservedCompressedSplitStorePageFaultFromActual.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_compressed_split_store_page_fault_ram_geometry
    sys h (half : word16) tlb (ic : ICacheState) : Prop :=
  let encoding := rvc_ordinary_store_encoding half in
  let w := rvc_store_width encoding in
  let va := bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding)) in
  let bytes := word_to_le_bytes w (read_xreg h (rvc_store_data_register encoding)) in
  let ram := sys_ram sys in
  (exists width rs1 rs2 offset, decode16 half = Some (I_Store width rs1 rs2 offset)) /\
  exists first,
    scalar_compressed_store_split_start h va w = Some first /\
    (forall pa walk tlb',
      translate_addr_direct cfg (hart_csr h) tlb (hart_priv h) AccStore va walk (TransOk pa tlb') ->
      bus_txns_step bus walk ram ram ->
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat first) = true) /\
    (forall pa_low mid_tlb walk_low,
      let mid_ram := mem_write_bytes ram pa_low (firstn (Z.to_nat first) bytes) in
      translate_addr_direct cfg (hart_csr h) tlb (hart_priv h) AccStore va walk_low (TransOk pa_low mid_tlb) ->
      bus_txns_step bus walk_low ram ram ->
      forall pa walk tlb',
        translate_addr_direct cfg (hart_csr h) mid_tlb (hart_priv h) AccStore
          (@add_vec_int 64 va first) walk (TransOk pa tlb') ->
        bus_txns_step bus walk mid_ram mid_ram ->
        pma_check_range cfg pa (width_bytes_Z w - first) AccStore false false = None \/
        sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa
          (Z.to_nat (width_bytes_Z w - first)) = true) /\
    (forall pa_low mid_tlb walk_low,
      translate_addr_direct cfg (hart_csr h) tlb (hart_priv h) AccStore va walk_low
        (TransOk pa_low mid_tlb) ->
      bus_txns_step bus walk_low ram ram ->
      forall addr byte, ic !! addr = Some byte ->
        bv_unsigned addr < bv_unsigned pa_low \/ bv_unsigned pa_low + first <= bv_unsigned addr).

Definition scalar_exact_board_observed_compressed_split_store_page_fault_from_actual_ram_observation i s mem sys h waiting trace : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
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
        scalar_exact_board_compressed_split_store_page_fault_ram_geometry sys h half tlb ic.

Definition scalar_exact_board_observed_compressed_split_store_page_fault_from_actual_ram_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    scalar_exact_board_observed_compressed_split_store_page_fault_from_actual_ram_observation i s mem sys h waiting trace.

Theorem scalar_exact_board_observed_compressed_split_store_page_fault_from_actual_ram_admits_source_run
    i s sys h waiting final final_mem trace :
  input_exit_wait i = false ->
  macro_ticks_once i ->
  boundary sys h s ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  scalar_exact_board_observed_compressed_split_store_page_fault_from_actual_ram_observation i s (board_memory sys) sys h waiting trace ->
  scalar_exact_board_observed_compressed_split_store_page_fault_ram_observation i s (board_memory sys) sys h waiting trace.
Proof.
  intros Hexit Htick Hinvariant Hrun.
  intros (address & execution & info & Hobserve & Htyped & Hcompressed & Hpolicy).
  exists address, execution, info.
  refine (conj Hobserve (conj Htyped (conj Hcompressed _))).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite Hexit in Hobserve, Htyped.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    (exception_code ExcStorePageFault) address execution info
    Hinvariant Hfixed Hobserve Htyped Hcompressed)
    as (_ & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & _).
  pose proof Hmatch as (Hfetch & Hbus & _).
  destruct (Hpolicy half fetch_txns tlb ic Hbits Hfetch Hbus)
    as ((w_src & rs1 & rs2 & offset & Hdecode) & first & Hgeometry & Hram_low & Hram_high & Hdisjoint).
  pose proof (rvc_ordinary_store_bits_from_source_decode half w_src rs1 rs2 offset Hdecode) as Hform.
  destruct (scalar_exact_board_observed_compressed_split_store_page_fault_source
    initial_ram disk sectors sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
    waiting final final_mem trace address first Hinvariant Hform Hmatch Hgeometry
    Hram_low Hram_high Hfixed Hobserve)
    as (data_tlb & data_txns & final_ram & Hsource & Hdata).
  intros other_half other_txns other_tlb other_ic Hother_bits Hother_fetch Hother_bus.
  assert (Hsame_half : half = other_half).
  { apply bv_eq. rewrite Hbits in Hother_bits.
    apply (f_equal bv_unsigned) in Hother_bits.
    now rewrite !bv_zero_extend_unsigned in Hother_bits by (change (16 <= 32)%N; lia). }
  subst other_half.
  pose proof Hinvariant as (_ & Hcoherent & _).
  pose proof (scalar_exact_board_served_compressed_fetch_result_unique h (sys_ram sys)
    fetch_txns half tlb ic (sys_ram sys) other_txns half other_tlb other_ic (sys_ram sys)
    Hcoherent Hfetch Hbus Hother_fetch Hother_bus) as Hsame_result.
  injection Hsame_result as Hsame_tlb Hsame_ic. subst other_tlb other_ic.
  split; [now exists w_src, rs1, rs2, offset|].
  exists first, data_txns, data_tlb, final_ram.
  exact (conj Hgeometry (conj Hsource (conj Hdata Hdisjoint))).
Qed.

Theorem scalar_exact_board_observed_compressed_split_store_page_fault_from_actual_ram_admits_source
    i s mem :
  scalar_exact_board_observed_compressed_split_store_page_fault_from_actual_ram_input i s mem ->
  scalar_exact_board_observed_compressed_split_store_page_fault_ram_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  refine (conj Hexit (conj Htick _)).
  intros sys h waiting final final_mem trace -> Hinvariant Hrun.
  exact (scalar_exact_board_observed_compressed_split_store_page_fault_from_actual_ram_admits_source_run i s sys h waiting final final_mem trace
    Hexit Htick Hinvariant Hrun (Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hrun)).
Qed.

Theorem scalar_exact_board_observed_compressed_split_store_page_fault_from_actual_ram_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_compressed_split_store_page_fault_from_actual_ram_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  exact (scalar_exact_board_observed_compressed_split_store_page_fault_ram_matcher
    initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm
    (scalar_exact_board_observed_compressed_split_store_page_fault_from_actual_ram_admits_source
      i s (board_memory sys) Hadmit) Hrun).
Qed.

End ObservedCompressedSplitStorePageFaultFromActual.
