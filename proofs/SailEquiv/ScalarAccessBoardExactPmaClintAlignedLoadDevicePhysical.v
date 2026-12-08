(** * Generated CLINT rejection of an unsupported aligned word or doubleword load *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed ScalarAccessPmaRangeComposition
  ScalarAccessGeometry ScalarAccessExecuteStore ScalarAccessBoardClintCheckedRead
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

From RocqVMProofs.SailEquiv Require Import HartStateEquiv PmpEquiv ScalarAccessPmpScan
  Sv39EquivPmpScan ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintNarrowCheckedRead ScalarAccessBoardExactPmaClintNarrowCheckedWrite
  ScalarAccessMmioStoreWidth ScalarAccessWriteAnnounce MemComposition
  ScalarAccessBoardExactPmaClintNarrowWindowPhysical
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintAlignedLoadDeviceSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma sail_checked_mem_read_clint_aligned_wide_fault {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (pa : paddr) (w : AccessWidth) (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (state : S) (info : ST.Phys_Mem_Access_Info) fault tpma tpmp tmmio tread :
  let width := width_bytes_Z w in
  w = W4 \/ w = W8 ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) width false)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) width (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, width) ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width (ST.Load ST.Data) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) width)
    state true state tmmio ->
  sail_run handle (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr pa) width)
    state (Values.Err fault) state tread ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) width false false false false)
    state (Values.Err fault) state trace.
Proof.
  cbn zeta. intros [-> | ->] Hpma Hsplit Hpmp Hmmio Hread.
  all: eexists; unfold Sail.checked_mem_read.
  all: eapply run_lift_then_catch; [exact no_extra | exact Hpma |].
  all: cbn beta iota zeta; rewrite mr_bind_return.
  all: rewrite Hsplit, mr_lift_return, mr_bind_return.
  all: cbn beta iota zeta.
  all: cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags].
  all: rewrite mr_lift_return, mr_bind_return.
  all: cbn beta iota zeta.
  all: cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  all: rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_assert_true, mr_lift_return, mr_bind_return.
  all: cbn [Sail.bits_of_physaddr].
  all: first [change (0 * 4) with 0 | change (0 * 8) with 0].
  all: rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
  all: eapply run_lift_then_catch3; [exact no_extra | exact Hpmp |].
  all: cbn beta iota zeta; rewrite mr_seq_return.
  all: eapply run_lift_then_catch3; [exact no_extra | exact Hmmio |].
  all: cbn beta iota zeta.
  all: eapply ScalarAccessBoardClintCheckedRead.scalar_clint_run_lift_then_catch4;
    [exact no_extra | exact Hread | constructor].
Qed.

Theorem scalar_exact_board_clint_aligned_physical_read_device_fault pa w cs eff sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let width := width_bytes_Z w in
  w = W4 \/ w = W8 ->
  scalar_clint_native_register_rejected pa w ->
  scalar_clint_window pa width ->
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
  intros mem width Hwide Hreject Hrange Hrem Hhart Hregions Hpmp Hlegal Hallow.
  destruct (proj1 (scalar_clint_native_rejected_mmio pa w (Z_to_bv 64 0) sys s
    Hrange Hreject Hhart)) as (tread & Hread).
  destruct (ScalarAccessBoardExactPmaClintNarrowWindowPhysical.scalar_clint_narrow_window_mmio_flag false pa w s mem Hrange Hhart)
    as (tmmio & Hmmio).
  assert (Hsize : 0 < width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) width = true).
  { unfold Sail.is_aligned_paddr. rewrite ScalarAccessGeometry.scalar_uint64, Hrem. reflexivity. }
  assert (Hpma : pma_check_range cfg pa width AccLoad false false = Some pma_mmio_attrs).
  { apply scalar_clint_window_pma; [lia|exact Hrange|tauto]. }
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
  destruct (sail_checked_mem_read_clint_aligned_wide_fault handle ltac:(intros T e [regs physical]; reflexivity)
    pa w (pmp_sail_priv eff) ST.PBMT_PMA (s, mem) (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)
    (ST.Physaddr pa, ST.E_Load_Access_Fault tt) _ tpmp tmmio tread
    Hwide Hpriority Hsplit Hpmp_run Hmmio Hread) as (trace & Hchecked).
  exists trace. now apply sail_mem_read_clint_from_checked_fault.
Qed.


Theorem scalar_exact_board_clint_aligned_physical_load_device_fault pa w cs priv tlb sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  let width := width_bytes_Z w in
  w = W4 \/ w = W8 ->
  scalar_clint_native_register_rejected pa w ->
  scalar_clint_window pa width ->
  Z.rem (bv_unsigned pa) width = 0 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  exists trace,
    sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) width false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa w
      [scalar_clint_window_load_fault_txn pa w] (LoadFault ExcLoadAccessFault pa tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_window_load_fault_txn pa w] sys sys.
Proof.
  intros mem eff width Hwide Hreject Hrange Hrem Hhart Hbare Hregions Hpmp Hlegal Hallow.
  destruct (scalar_exact_board_clint_aligned_source_load_device_fault pa w cs priv tlb sys
    Hreject Hrange Hrem Hbare Hallow) as (Hsource & Hbus).
  destruct (scalar_exact_board_clint_aligned_physical_read_device_fault pa w cs eff sys s
    Hwide Hreject Hrange Hrem Hhart Hregions Hpmp Hlegal Hallow) as (trace & Hread).
  exists trace. exact (conj Hread (conj Hsource Hbus)).
Qed.
