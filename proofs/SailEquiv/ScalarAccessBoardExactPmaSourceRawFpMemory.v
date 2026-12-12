(** * Source-driven replay for raw FLW, FLD, FSW, and FSD *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SailBridge SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessRawFpMemoryEncoding ScalarAccessFpLoadExecution
  ICacheBoundary ScalarAccessBoardExactPmaSourceRawFpClintLowStore
  ScalarAccessBoardExactPmaSourceRawFpSplitStore
  ScalarAccessBoardExactPmaSourceRawFpLoad ScalarAccessBoardExactPmaSourceRawFpStore.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_fp_memory_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic fmt,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    (bv_extract 0 7 raw = Z_to_bv 7 0x07 \/ bv_extract 0 7 raw = Z_to_bv 7 0x27) /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
    (bv_extract 0 7 raw = Z_to_bv 7 0x27 ->
    let rs := bv_extract 15 5 raw in
    let src := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    let w := scalar_fp_access_width fmt in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    (forall walk pa tlb_data,
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true ->
      scalar_first_denied (scalar_physical_checks cs eff AccStore pa (width_bytes w) pma_ram_attrs) = None ->
      icache_byte_matches_ram (sys_ram sys) ic ->
      icache_byte_matches_ram (mem_write_bytes (sys_ram sys) pa
        (word_to_le_bytes w (read_freg h src))) ic) /\
    scalar_exact_board_source_raw_fp_split_store_cache_preserved sys h /\
    scalar_exact_board_source_raw_fp_clint_low_store_cache_preserved sys h).

Definition scalar_exact_board_source_raw_fp_memory_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    scalar_exact_board_source_raw_fp_memory_case sys h.

Theorem scalar_exact_board_source_raw_fp_memory_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_memory_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl)
    as (Hwait & Hnone & raw & fetch_txns & tlb & ic & fmt & Hfetch & Hbus & [Hopcode | Hopcode] & Hfmt & Hcache).
  - eapply scalar_exact_board_source_raw_fp_load_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|].
    exists raw, fetch_txns, tlb, ic, fmt.
    exact (conj Hfetch (conj Hbus (conj Hopcode Hfmt))).
  - eapply scalar_exact_board_source_raw_fp_store_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|].
    exists raw, fetch_txns, tlb, ic, fmt.
    exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hfmt (Hcache Hopcode))))).
Qed.
