(** * Admit observed RAM split LOAD page faults directly from Sail *)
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
  ScalarAccessRvcOrdinaryLoadDecode ScalarAccessRvcOrdinaryLoadDecodeInverse
  ScalarAccessBoardExactPmaCompressedLoadRamExecutionReflect
  ScalarAccessBoardExactPmaObservedCompressedTrapFetch ScalarAccessBoardExactPmaCompressedFetchResultUnique
  ScalarAccessBoardExactPmaObservedCompressedSplitLoadPageFault
  ScalarAccessBoardExactPmaObservedCompressedSplitLoadPageFaultFromActual
  ScalarAccessBoardExactPmaRawCompressedSplitLoadPageFaultSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ObservedCompressedSplitLoadPageFault.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_compressed_split_load_page_fault_ram_policy sys h (half : word16) tlb : Prop :=
  let encoding := rvc_ordinary_load_encoding half in
  let w := rvc_load_width encoding in
  let va := bv_add (read_xreg h (rvc_load_base encoding)) (sext64 (rvc_load_offset encoding)) in
  let ram := sys_ram sys in
  let cs := hart_csr h in
  let priv := hart_priv h in
  (exists w' signed rd rs offset, decode16 half = Some (I_Load w' signed rd rs offset)) /\
  exists first,
    let va_high := @add_vec_int 64 va first in
    scalar_compressed_load_split_start h va w = Some first /\
    (forall pa walk tlb',
      translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
      bus_txns_step bus walk ram ram ->
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat first) = true) /\
    (forall pa_low mid_tlb walk_low reads_low,
      translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) ->
      scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, Z.to_nat first)]
        (walk_low ++ reads_low) (LoadOk (mem_read_bytes ram pa_low (Z.to_nat first)) mid_tlb) ->
      bus_txns_step bus (walk_low ++ reads_low) ram ram ->
      forall pa walk tlb',
        translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk (TransOk pa tlb') ->
        bus_txns_step bus walk ram ram ->
        pma_check_range cfg pa (width_bytes_Z w - first) AccLoad false false = None \/
        sail_physical_byte_range (vb_ram_base board) (vb_ram_size board)
          pa (Z.to_nat (width_bytes_Z w - first)) = true).

Definition scalar_exact_board_observed_compressed_split_load_page_fault_ram_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists address execution info,
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false (exception_code ExcLoadPageFault) address) /\
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting (ST.Step_Execute (execution, info))) /\
      ST.instr_info_compressed info = true /\
      forall half fetch_txns tlb ic,
        ST.instr_info_instbits info = bv_zero_extend 32 half ->
        fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
        bus_txns_step bus fetch_txns (sys_ram sys) (sys_ram sys) ->
        scalar_exact_board_compressed_split_load_page_fault_ram_policy sys h half tlb.

Theorem scalar_exact_board_observed_compressed_split_load_page_fault_ram_admissible i s mem :
  scalar_exact_board_observed_compressed_split_load_page_fault_ram_input i s mem ->
  scalar_exact_board_observed_compressed_split_load_page_fault_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit). refine (conj Hexit (conj Htick _)).
  intros sys h waiting final final_mem trace Hmem Hinvariant Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (address & execution & info & Hobserve & Htyped & Hcompressed & Hroute).
  exists (exception_code ExcLoadPageFault), address, execution, info.
  refine (conj Hobserve (conj Htyped (conj Hcompressed _))).
  subst mem.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite Hexit in Hobserve, Htyped.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    (exception_code ExcLoadPageFault) address execution info Hinvariant Hfixed Hobserve Htyped Hcompressed)
    as (_ & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & _).
  pose proof Hmatch as (Hfetch & Hbus & _).
  destruct (Hroute half fetch_txns tlb ic Hbits Hfetch Hbus)
    as ((w_source & signed & rd & rs & imm & Hdecode) & first & Hgeometry & Hram_low & Hhigh).
  pose proof (rvc_ordinary_load_bits_from_source_decode half w_source signed rd rs imm Hdecode)
    as Hform.
  destruct (scalar_exact_board_split_compressed_load_observed_page_fault_source
    initial_ram disk sectors sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
    waiting final final_mem trace address first Hinvariant Hform Hmatch Hgeometry Hram_low Hhigh
    Hfixed Hobserve) as (data_tlb & data_txns & Hsource & Hdata).
  intros other_half other_txns other_tlb other_ic Hother_bits Hother_fetch Hother_bus.
  assert (Hsame_half : half = other_half).
  { apply bv_eq. rewrite Hbits in Hother_bits.
    apply (f_equal bv_unsigned) in Hother_bits.
    now rewrite !bv_zero_extend_unsigned in Hother_bits by (change (16 <= 32)%N; lia). }
  subst other_half.
  pose proof Hinvariant as (_ & Hcoherent & _).
  pose proof (scalar_exact_board_served_compressed_fetch_result_unique h (sys_ram sys)
    fetch_txns half tlb ic (sys_ram sys) other_txns half other_tlb other_ic (sys_ram sys)
    Hcoherent Hfetch Hbus Hother_fetch Hother_bus) as Hfetch_same.
  injection Hfetch_same as Htlb Hic. subst other_tlb.
  split.
  - now exists w_source, signed, rd, rs, imm.
  - exists first, data_txns, address, data_tlb. exact (conj Hgeometry (conj Hsource Hdata)).
Qed.

Theorem scalar_exact_board_observed_compressed_split_load_page_fault_ram_is_framed i s mem :
  scalar_exact_board_observed_compressed_split_load_page_fault_ram_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intro Hinput.
  apply scalar_exact_board_observed_compressed_split_load_page_fault_is_framed.
  now apply scalar_exact_board_observed_compressed_split_load_page_fault_ram_admissible.
Qed.

Theorem scalar_exact_board_observed_compressed_split_load_page_fault_ram_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_compressed_split_load_page_fault_ram_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  destruct (scalar_exact_board_observed_compressed_split_load_page_fault_ram_is_framed
    i s (board_memory sys) Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hpmm Hrun)
    as (sys' & h' & cause & address & txns & Hmem & Hround).
  exists sys', h', (mkHartMacroObservation (HTrap false cause address) txns).
  exact (conj Hmem Hround).
Qed.

End ObservedCompressedSplitLoadPageFault.
