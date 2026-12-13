(** * Generated aligned CLINT store fault at a rejected native-width register *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintNarrowWindowPhysical
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaClintAlignedRejectedStoreSource.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed ScalarAccessPmaRangeComposition
  ScalarAccessGeometry ScalarAccessExecuteStore ScalarAccessBoardClintCheckedRead
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

From RocqVMProofs.SailEquiv Require Import HartStateEquiv PmpEquiv ScalarAccessPmpScan
  Sv39EquivPmpScan ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintNarrowCheckedRead ScalarAccessBoardExactPmaClintNarrowCheckedWrite
  ScalarAccessMmioStoreWidth ScalarAccessWriteAnnounce MemComposition.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_clint_native_window_checked_store_device_fault pa w (source : word64) cs priv sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z w in
  scalar_clint_native_register_rejected pa w ->
  scalar_clint_window pa width ->
  Z.rem (bv_unsigned pa) width = 0 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  exists ea_trace write_trace,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) width (pmp_sail_priv eff)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) ea_trace /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) width (scalar_store_payload w source)
      (pmp_sail_priv eff) (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) write_trace.
Proof.
  intros mem eff width Hreject Hrange Hrem Hhart Hregions Hpmp Hlegal Hallow.
  destruct (proj2 (scalar_clint_native_rejected_mmio pa w source sys s Hrange Hreject Hhart))
    as (twrite & Hwrite).
  destruct (ScalarAccessBoardExactPmaClintNarrowWindowPhysical.scalar_clint_narrow_window_mmio_flag true pa w s mem Hrange Hhart)
    as (tmmio & Hmmio).
  assert (Hsize : 0 < width <= 8).
  { destruct w; cbv [width width_bytes_Z width_bytes]; lia. }
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) width = true).
  { unfold Sail.is_aligned_paddr. rewrite ScalarAccessGeometry.scalar_uint64, Hrem. reflexivity. }
  assert (Hpma : pma_check_range cfg pa width AccStore false false = Some pma_mmio_attrs).
  { apply scalar_clint_window_pma; [lia|exact Hrange|tauto]. }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa width
    ltac:(lia) Hregions Hsize) as (tpma & Hsail_pma).
  change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa width AccStore false false = Some pma_mmio_attrs) in Hpma.
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Halign in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) width false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa width eff AccStore Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (tpmp & Hpmp_run).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff pa w AccStore))
    (s, mem) tpmp) in Hpmp_run.
  rewrite Hallow in Hpmp_run.
  pose proof (sail_split_misaligned_aligned pa w 0 ST.CannotSplit Hrem) as Hsplit.
  assert (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs physical]. reflexivity. }
  destruct (sail_mem_write_ea_mmio_single handle Hnoextra pa (pmp_sail_priv eff) ST.PBMT_PMA
    (s, mem) (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0) w _ tpmp tmmio
    Halign Hpriority Hsplit Hpmp_run Hmmio) as (tea & Hea).
  destruct (sail_checked_mem_write_mmio_single_fault handle Hnoextra pa (pmp_sail_priv eff) ST.PBMT_PMA
    (s, mem) (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0) w (scalar_store_payload w source)
    (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt) _ tpmp tmmio twrite
    Halign Hpriority Hsplit Hpmp_run Hmmio Hwrite) as (tchecked & Hchecked).
  exists tea, (tchecked ++ []). split; [exact Hea|].
  - unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
    eapply sail_run_bind; [exact Hchecked |]. cbn beta iota zeta. constructor.
Qed.
