(** * Generated physical faults for aligned rejected SIG reads *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv MemComposition
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessPmaRangeComposition ScalarAccessGeometry ScalarAccessExecuteStore
  ScalarAccessPmpScan Sv39EquivPmpScan ScalarAccessTranslatedRamRead
  ScalarAccessBoardClintWordCheckedRead ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessReadFirstMmioFault ScalarAccessBoardClintCheckedRead
  ScalarAccessBoardExactPmaClintNarrowCheckedRead
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultMmio.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_aligned_sig_load_read_device_fault_physical pa w cs eff sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let width := width_bytes_Z w in
  scalar_sig_load_register_rejected pa w ->
  range_contains sail_sig_base sail_sig_size pa w = true ->
  Z.rem (bv_unsigned pa) width = 0 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  exists trace,
    sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) width false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros mem width Hreject Hrange Hrem Hhart Hregions Hpmp Hlegal Hallow.
  destruct (scalar_exact_board_translated_aligned_sig_load_rejected_mmio pa w sys s
    Hrange Hreject Hhart) as (tmmio & tread & Hmmio & Hread).
  assert (Hsize : 0 < width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) width = true).
  { unfold Sail.is_aligned_paddr. rewrite ScalarAccessGeometry.scalar_uint64, Hrem. reflexivity. }
  assert (Hpma : pma_check_range cfg pa width AccLoad false false = Some pma_mmio_attrs).
  { exact (scalar_exact_board_sig_load_aperture_pma pa w Hrange). }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s false pa width
    ltac:(lia) Hregions Hsize) as (tpma & Hsail_pma).
  change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa width AccLoad false false = Some pma_mmio_attrs) in Hpma.
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Halign in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) width false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa width eff AccLoad Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (tpmp & Hpmp_run).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) eff pa w AccLoad))
    (s, mem) tpmp) in Hpmp_run.
  rewrite Hallow in Hpmp_run.
  pose proof (sail_split_misaligned_aligned pa w 0 ST.CannotSplit Hrem) as Hsplit.
  pose proof (ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero pa) as Hzero.
  destruct (sail_checked_scalar_read_first_mmio_fault handle
    ltac:(intros T e [regs physical]; reflexivity) width 1 width
    (pmp_sail_priv eff) ST.PBMT_PMA pa (s, mem)
    (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0) (tpma ++ []) tpmp tmmio tread
    ltac:(reflexivity) Hpriority Hsplit
    ltac:(rewrite Hzero; exact Hpmp_run)
    ltac:(rewrite Hzero; exact Hmmio)
    ltac:(rewrite Hzero; exact Hread)) as (trace & Hchecked).
  exists trace. now apply sail_mem_read_clint_from_checked_fault.
Qed.
