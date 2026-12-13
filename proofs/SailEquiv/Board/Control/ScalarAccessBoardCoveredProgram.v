(** * Sufficient instruction conditions for replay of the covered board schedule *)
From Stdlib Require Import ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  CsrComposition CsrEquiv_PlainRw WfiEquiv_ActiveBody
  ScalarAccessBoardInitialBare ScalarAccessBoardReservationProfile ScalarAccessBoardFetchReplay
  ScalarAccessBoardDispatchCoverage ScalarAccessBoardDispatchSchedule
  ScalarAccessBoardDispatchInteger ScalarAccessBoardDispatchFence
  ScalarAccessBoardDispatchBaseResidual ScalarAccessBoardDispatchExtendedBase
  ScalarAccessBoardDispatchDataResidual ScalarAccessBoardDispatchMscratch
  EcallEbreakEquiv_ActiveMacro ScalarAccessBoardDispatchEbreak ScalarAccessPointerMask
  ScalarAccessBoardDispatchLoadPmpFault ScalarAccessBoardDispatchStoreTranslationFault
  ScalarAccessBoardDispatchStorePmpFault ScalarAccessBoardDispatchRvcControlCoverage
  ScalarAccessBoardDispatchEcall ScalarAccessBoardDispatchZba ScalarAccessBoardDispatchMtime
  ScalarAccessBoardDispatchMtimecmp ScalarAccessBoardMtimecmpRead
  ScalarAccessBoardDispatchFpSign ScalarAccessFpSignEncoding
  ScalarAccessBoardDispatchFpMove ScalarAccessFpMoveEncoding
  ScalarAccessBoardDispatchAmoMisaligned.

Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.
Local Definition board := sail_rva20s64_board_config 0x80000000.

Definition scalar_base_mscratch_encoding h (raw : word32) : Prop :=
  hart_priv h = PrivM /\
  bv_extract 0 7 raw = Z_to_bv 7 0x73 /\
  bv_extract 20 12 raw = plain_mscratch_addr /\
  exists op, bv_extract 12 3 raw = csr_funct3 false op.

Inductive scalar_base_aligned_ram_load_pmp_fault sys h s tlb (raw : word32) : Prop :=
| ScalarBaseAlignedRamLoadPmpFault w signed rd rs delta walk pa tlb_data :
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    let va := bv_add (read_xreg h rs) delta in
    bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
    decode32 raw = Some (I_Load w signed rd rs delta) ->
    (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
    is_aligned va w = true ->
    translate_addr_direct (board_to_platform_cfg board 0) cs tlb priv AccLoad va walk (TransOk pa tlb_data) ->
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk
      (sys_ram sys) (sys_ram sys) ->
    pmp_check (csr_pmp cs) eff pa w AccLoad = false ->
    range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
    scalar_base_aligned_ram_load_pmp_fault sys h s tlb raw.

Inductive scalar_base_aligned_store_translation_fault sys h tlb (raw : word32) : Prop :=
| ScalarBaseAlignedStoreTranslationFault w rs1 rs2 delta walk exc :
    let va := bv_add (read_xreg h rs1) delta in
    bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
    decode32 raw = Some (I_Store w rs1 rs2 delta) ->
    is_aligned va w = true ->
    translate_addr_direct (board_to_platform_cfg board 0) (hart_csr h) tlb (hart_priv h)
      AccStore va walk (TransFault exc) ->
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk
      (sys_ram sys) (sys_ram sys) ->
    scalar_base_aligned_store_translation_fault sys h tlb raw.

Inductive scalar_base_aligned_ram_store_pmp_fault sys h s tlb (raw : word32) : Prop :=
| ScalarBaseAlignedRamStorePmpFault w rs1 rs2 delta walk pa tlb_data :
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    let va := bv_add (read_xreg h rs1) delta in
    bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
    decode32 raw = Some (I_Store w rs1 rs2 delta) ->
    (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
    is_aligned va w = true ->
    translate_addr_direct (board_to_platform_cfg board 0) cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk
      (sys_ram sys) (sys_ram sys) ->
    pmp_check (csr_pmp cs) eff pa w AccStore = false ->
    range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
    scalar_base_aligned_ram_store_pmp_fault sys h s tlb raw.

Definition scalar_base_zba_register_encoding (raw : word32) : Prop :=
  (bv_extract 0 7 raw = Z_to_bv 7 0x33 \/ bv_extract 0 7 raw = Z_to_bv 7 0x3b) /\
  exists op rd rs1 rs2,
    decode32 raw = Some (I_Bitmanip op rd rs1 rs2) /\ scalar_zba_register_op op.

Definition scalar_base_clint_timer_load_encoding h s (raw : word32) : Prop :=
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  bv_extract 0 7 raw = Z_to_bv 7 0x03 /\
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 /\
  eff = PrivM /\
  scalar_pmm_disabled s PrivM /\
  exists addr rd rs delta,
    (addr = scalar_board_mtime_addr \/ addr = scalar_mtimecmp0_pa) /\
    pmp_check (csr_pmp cs) eff addr W8 AccLoad = true /\
    decode32 raw = Some (I_Load W8 true rd rs delta) /\
    bv_add (read_xreg h rs) delta = addr.

Definition scalar_base_fp_sign_encoding h (raw : word32) : Prop :=
  fp_enabled (hart_csr h) = true /\
  bv_extract 0 7 raw = Z_to_bv 7 0x53 /\
  exists fmt op,
    bv_extract 25 7 raw = fp_sign_funct7 fmt /\
    bv_extract 12 3 raw = fp_sign_funct3 op.

Definition scalar_base_fp_move_encoding h (raw : word32) : Prop :=
  fp_enabled (hart_csr h) = true /\
  bv_extract 0 7 raw = Z_to_bv 7 0x53 /\
  bv_extract 12 3 raw = Z_to_bv 3 0 /\
  exists fmt from_x, bv_extract 20 12 raw = fp_move_imm12 fmt from_x.

Definition scalar_base_covered_encoding sys h s tlb raw : Prop :=
  scalar_base_integer_encoding raw \/
  scalar_base_fence_encoding raw \/
  (raw = wfi_base_word /\ (hart_priv h = PrivM \/ hart_priv h = PrivS)) \/
  scalar_base_aligned_ram_encoding sys h s tlb raw \/
  scalar_base_return_flush_lrsc_encoding h s raw \/
  scalar_base_load_translation_fault_encoding sys h tlb raw \/
  scalar_base_fp_minmax_encoding h raw \/
  scalar_base_mscratch_encoding h raw \/
  (raw = sync_instruction_word MachineEbreak) \/
  (raw = sync_instruction_word MachineEcall) \/
  scalar_base_aligned_ram_load_pmp_fault sys h s tlb raw \/
  scalar_base_aligned_store_translation_fault sys h tlb raw \/
  scalar_base_aligned_ram_store_pmp_fault sys h s tlb raw \/
  scalar_base_zba_register_encoding raw \/
  scalar_base_clint_timer_load_encoding h s raw \/
  scalar_base_fp_sign_encoding h raw \/
  scalar_base_fp_move_encoding h raw \/
  scalar_base_misaligned_amo_encoding h s raw.

Section CoveredProgram.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition reachable sys :=
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys.

Local Definition no_interrupt sys h :=
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None.

Definition scalar_board_program_base_covered : Prop :=
  forall sys h s txns raw tlb ic,
    reachable sys ->
    R_scalar_board_reservation_boundary sys h s ->
    hart_wait h = false ->
    no_interrupt sys h ->
    scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
      (ST.F_Base raw) tlb ->
    scalar_base_covered_encoding sys h s tlb raw.

Definition scalar_board_program_compressed_covered : Prop :=
  forall sys h s txns half tlb ic,
    reachable sys ->
    R_scalar_board_reservation_boundary sys h s ->
    hart_wait h = false ->
    no_interrupt sys h ->
    scalar_board_fetch_replay sys h txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
      (ST.F_RVC half) tlb ->
    scalar_compressed_covered_with_control half.

Theorem scalar_board_program_successful_fetch_coverage :
  scalar_board_program_base_covered ->
  scalar_board_program_compressed_covered ->
  scalar_board_successful_fetch_coverage initial_ram disk sectors.
Proof.
  intros Hbase Hcompressed.
  apply scalar_board_successful_fetch_coverage_from_base_and_compressed.
  - apply scalar_base_fetch_coverage_after_load_translation_fault_and_fp_minmax.
    intros step_no sys h s txns raw tlb ic Hreach Hprofile Hwait Hnone Hinteger Hfence Hwfi
      Hram Hsystem Hfault Hfp Hfetch.
    destruct (Hbase sys h s txns raw tlb ic Hreach Hprofile Hwait Hnone Hfetch)
      as [Hknown|[Hknown|[Hknown|[Hknown|[Hknown|[Hknown|[Hknown|
        [Hscratch|[Hbreak|[Hcall|[Hload_pmp|[Hstore_translation|[Hstore_pmp|[Hzba|[Htimer|Hadditional]]]]]]]]]]]]]]];
      try contradiction.
    + destruct Hscratch as (Hmachine & Hop & Hcsr & op & Hkind).
      exact (scalar_sail_board_dispatch_raw_mscratch sys h s step_no txns raw tlb ic op
        Hprofile Hwait Hnone Hmachine Hop Hcsr Hkind Hfetch).
    + exact (scalar_sail_board_dispatch_reachable_ebreak initial_ram disk sectors sys h s step_no
        txns raw tlb ic Hreach Hprofile Hwait Hnone Hbreak Hfetch).
    + exact (scalar_sail_board_dispatch_reachable_ecall initial_ram disk sectors sys h s step_no
        txns raw tlb ic Hreach Hprofile Hwait Hnone Hcall Hfetch).
    + destruct Hload_pmp as [w signed rd rs delta walk pa tlb_data cs priv eff va Hop Hdecode Hpmm Halign
        Htranslate Hwalk Hdeny Hrange].
      exact (scalar_sail_board_dispatch_reachable_aligned_ram_load_pmp_fault initial_ram disk sectors
        sys h s step_no txns raw w signed rd rs delta tlb ic pa tlb_data walk
        Hreach Hprofile Hwait Hnone Hop Hdecode Hfetch Hpmm Halign Htranslate Hwalk Hdeny Hrange).
    + destruct Hstore_translation as [w rs1 rs2 delta walk exc va Hop Hdecode Halign Htranslate Hwalk].
      exact (scalar_sail_board_dispatch_reachable_aligned_store_translation_fault initial_ram disk sectors
        sys h s step_no txns raw w rs1 rs2 delta tlb ic walk exc
        Hreach Hprofile Hwait Hnone Hop Hdecode Hfetch Halign Htranslate Hwalk).
    + destruct Hstore_pmp as [w rs1 rs2 delta walk pa tlb_data cs priv eff va Hop Hdecode Hpmm Halign
        Htranslate Hwalk Hdeny Hrange].
      exact (scalar_sail_board_dispatch_reachable_aligned_ram_store_pmp_fault initial_ram disk sectors
        sys h s step_no txns raw w rs1 rs2 delta tlb ic pa tlb_data walk
        Hreach Hprofile Hwait Hnone Hop Hdecode Hfetch Hpmm Halign Htranslate Hwalk Hdeny Hrange).
    + destruct Hzba as (Hop & op & rd & rs1 & rs2 & Hdecode & Hkind).
      exact (scalar_sail_board_dispatch_zba sys h s step_no txns raw op rd rs1 rs2 tlb ic
        Hprofile Hwait Hnone Hop Hdecode Hkind Hfetch).
    + destruct Htimer as
        (Hop & Hhartid & Hmachine & Hpmm & addr & rd & rs & delta & [-> | ->] & Hallow & Hdecode & Haddr).
      * exact (scalar_sail_board_dispatch_reachable_mtime_load initial_ram disk sectors sys h s step_no
          txns raw rd rs delta tlb ic Hreach Hprofile Hwait Hnone Hop Hdecode Hfetch Hhartid Haddr
          Hmachine Hpmm Hallow).
      * exact (scalar_sail_board_dispatch_reachable_mtimecmp0_load initial_ram disk sectors sys h s step_no
          txns raw rd rs delta tlb ic Hreach Hprofile Hwait Hnone Hop Hdecode Hfetch Hhartid Haddr
          Hmachine Hpmm Hallow).
    + destruct Hadditional as [Hsign | [Hmove | Hamo]].
      * destruct Hsign as (Hfs & Hop & fmt & op & Hfmt & Hkind).
        exact (scalar_sail_board_dispatch_raw_fp_sign sys h s step_no txns raw tlb ic fmt op
          Hprofile Hwait Hnone Hfs Hop Hfmt Hkind Hfetch).
      * destruct Hmove as (Hfs & Hop & Hfunct3 & fmt & from_x & Himm).
        exact (scalar_sail_board_dispatch_raw_fp_move sys h s step_no txns raw tlb ic fmt from_x
          Hprofile Hwait Hnone Hfs Hop Himm Hfunct3 Hfetch).
      * exact (scalar_sail_board_dispatch_reachable_misaligned_amo initial_ram disk sectors
          sys h s step_no txns raw tlb ic Hreach Hprofile Hwait Hnone Hamo Hfetch).
  - apply scalar_compressed_fetch_coverage_after_alu_nop_and_control.
    intros step_no sys h s txns half tlb ic Hreach Hprofile Hwait Hnone Hother Hfetch.
    exfalso. exact (Hother (Hcompressed sys h s txns half tlb ic Hreach Hprofile Hwait Hnone Hfetch)).
Qed.

Definition realize_covered_board_program_in_relaxed_board
    (Hbase : scalar_board_program_base_covered)
    (Hcompressed : scalar_board_program_compressed_covered)
    admissible inputs boundaries sf memf :=
  @realize_scalar_schedule_from_fetch_dispatch
    _ initial_ram disk sectors (scalar_board_program_successful_fetch_coverage Hbase Hcompressed)
    admissible inputs boundaries sf memf.
End CoveredProgram.
