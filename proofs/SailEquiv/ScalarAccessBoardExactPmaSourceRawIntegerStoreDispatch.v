(** * Dispatch base integer STORE from the source fetch through virtual store geometry. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions gmap.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  ICacheBoundary ScalarAccessGeometry MemComposition
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardMachinePmmFramedChain
  SailMacroOutcome ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessSourceTranslationTotal
  ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardExactPmaSourceRawIntegerBareAlignedSigNativeStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedRamStoreDispatch
  ScalarAccessBoardExactPmaSourceRawIntegerMisalignedRamStoreDispatch.
Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_raw_integer_aligned_store_admission sys h tlb
    (ic : ICacheState) w va src : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  forall pa tlb_data walk,
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) ->
    pmp_check (csr_pmp cs) eff pa w AccStore = true ->
    range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
    icache_byte_matches_ram
      (mem_write_bytes (sys_ram sys) pa (word_to_le_bytes w (read_xreg h src))) ic.

Definition scalar_exact_board_source_raw_integer_store_dispatch_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic w,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    let rs := bv_extract 15 5 raw in
    let src := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    raw = encode_store w imm rs src /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    (if is_aligned va w
     then scalar_exact_board_raw_integer_aligned_store_admission sys h tlb ic w va src
     else scalar_exact_board_raw_integer_misaligned_store_cache sys h tlb ic w va src).

Definition scalar_exact_board_source_raw_integer_store_dispatch_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_store_dispatch_case sys h.

Theorem scalar_exact_board_source_raw_integer_store_dispatch_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_store_dispatch_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick
    (Hwait & Hnone & raw & fetch_txns & tlb & ic & w & Hfetch & Hbus & Hopcode & Hroute) Hrun.
  set (rs := bv_extract 15 5 raw) in *.
  set (src := bv_extract 20 5 raw) in *.
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  cbv zeta in Hroute.
  destruct (is_aligned va w) eqn:Halign.
  - eapply scalar_exact_board_source_raw_integer_aligned_ram_store_dispatch_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|].
    exists raw, fetch_txns, tlb, ic, w.
    refine (conj Hfetch (conj Hbus (conj Hopcode (conj Halign _)))).
    exact (scalar_exact_board_raw_integer_aligned_store_route_from_cache
      sys h tlb ic w va src Hroute).
  - eapply scalar_exact_board_source_raw_integer_misaligned_ram_store_dispatch_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|].
    exists raw, fetch_txns, tlb, ic, w.
    refine (conj Hfetch (conj Hbus (conj Hopcode (conj Halign _)))).
    exact (scalar_exact_board_raw_integer_misaligned_store_route_from_cache
      sys h tlb ic w va src Halign Hroute).
Qed.

Theorem scalar_exact_board_source_raw_integer_store_dispatch_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_store_dispatch_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_store_dispatch_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.
