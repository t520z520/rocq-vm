(** * Dispatch raw integer memory instructions from their source fetch. *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SailBridge SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessRawLoadStoreEncoding MemComposition
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedLoadDispatch
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedRamStoreDispatch
  ScalarAccessBoardExactPmaSourceRawIntegerMisalignedRamStoreDispatch
  ScalarAccessBoardExactPmaSourceRawIntegerLoadDispatch
  ScalarAccessBoardExactPmaSourceRawIntegerStoreDispatch.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_integer_memory_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    let rs := bv_extract 15 5 raw in
    let funct3 := bv_unsigned (bv_extract 12 3 raw) in
    (bv_extract 0 7 raw = Z_to_bv 7 0x03 /\ funct3 <> 7) \/
    (bv_extract 0 7 raw = Z_to_bv 7 0x23 /\ funct3 < 4 /\
     let imm := scalar_raw_store_immediate raw in
     let src := bv_extract 20 5 raw in
     let va := bv_add (read_xreg h rs) (sext64 imm) in
     forall w,
       raw = encode_store w imm rs src ->
       if is_aligned va w then scalar_exact_board_raw_integer_aligned_store_admission sys h tlb ic w va src
       else scalar_exact_board_raw_integer_misaligned_store_cache sys h tlb ic w va src).

Definition scalar_exact_board_source_raw_integer_memory_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    scalar_exact_board_source_raw_integer_memory_case sys h.

Theorem scalar_exact_board_source_raw_integer_memory_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_memory_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl)
    as (Hwait & Hnone & raw & fetch_txns & tlb & ic & Hfetch & Hbus & Hcase).
  destruct Hcase as [(Hop & Hfunct) | (Hop & Hfunct & Hroute)].
  - eapply scalar_exact_board_source_raw_integer_load_dispatch_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|].
    exists raw, fetch_txns, tlb, ic.
    exact (conj Hfetch (conj Hbus (conj Hop Hfunct))).
  - destruct (scalar_raw_store_candidate raw Hop Hfunct) as (w & Hencoded & _).
    eapply scalar_exact_board_source_raw_integer_store_dispatch_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|].
    exists raw, fetch_txns, tlb, ic, w.
    exact (conj Hfetch (conj Hbus (conj Hencoded (Hroute w Hencoded)))).
Qed.
