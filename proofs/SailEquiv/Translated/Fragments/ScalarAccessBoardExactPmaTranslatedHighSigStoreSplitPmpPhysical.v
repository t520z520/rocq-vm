(** * Generated announcement of a byte-PMP fault in a high SIG store *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  HartStateEquiv PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardExactPmaClintNarrowCheckedRead
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses ScalarAccessPmaRangeComposition
  ScalarAccessExecuteStore ScalarAccessGeometry ScalarAccessSourceGeometry
  ScalarAccessMmioStoreWidth ScalarAccessWriteLoop ScalarAccessWriteAnnounce MemMisalignedMacro
  ScalarAccessBoardExactPmaClintWordOddOffsetStoreFault
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNarrowWindowPhysical
  ScalarAccessBoardExactPmaClintSplitWindowSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition split_info := ST.Build_Phys_Mem_Access_Info ST.CanSplit 0.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaClintW8SecondPmpStore
  ScalarAccessBoardExactPmaTranslatedHighSigStoreRejectedSplitPhysical
  ScalarAccessBoardExactPmaTranslatedHighSigStoreSplitPmpPlan.

Theorem sail_sig_version_split_store_pmp_fault count cs priv sys s fault :
  let pa := scalar_board_sig_version_write_pa_focused in
  let width := Z.of_nat (S count) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  (count = 4%nat \/ count = 6%nat) ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccStore pa (S count) pma_mmio_attrs) = Some fault ->
  exists tea,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) width ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt)) (s, mem) tea.
Proof.
  intros pa width mem eff ps Hcount Hid Hregions Hpmp Hlegal Hdeny.
  destruct (scalar_sig_split_store_first_pmp_denied cs eff count fault Hcount Hdeny)
    as (denied & Hidx & Haddr & Hdeny_bit & Hallow).
  assert (Hwidth : 0 < width <= 8).
  { unfold width. destruct Hcount as [-> | ->]; split; reflexivity || lia. }
  assert (Hshape : Sail.split_misaligned (ST.Physaddr pa) width 0 ST.CanSplit = ST.returnM (width, 1)).
  { unfold pa, width. destruct Hcount as [-> | ->]; reflexivity. }
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) width = false).
  { unfold pa, width. destruct Hcount as [-> | ->]; reflexivity. }
  assert (Hpma : pma_check_range cfg pa width AccStore false false = Some pma_mmio_attrs).
  { unfold pa, width. destruct Hcount as [-> | ->]; reflexivity. }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa width
    ltac:(split; [reflexivity | apply Z.le_refl]) Hregions Hwidth) as (tpma & Hsail_pma).
  change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa width AccStore false false = Some pma_mmio_attrs) in Hpma.
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Halign in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA ps
      (ST.Physaddr pa) width false)
    (s, mem) (Values.Ok split_info) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  assert (Hchunks : forall i, 0 <= i < denied ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * 1)) in
    exists tp tm,
      sail_run handle (Sail.pmpCheck addr 1 (ST.Store ST.Data) ps) (s, mem) None (s, mem) tp /\
      sail_run handle (Sail.within_mmio_writable addr 1) (s, mem) true (s, mem) tm).
  { intros i Hi addr. unfold addr. rewrite Z.mul_1_r, sail_scalar_address_offset.
    set (a := bv_add_Z pa i).
    destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
      a 1 eff AccStore Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (tp & Hp).
    change (sail_run handle (Sail.pmpCheck (ST.Physaddr a) 1 (ST.Store ST.Data) ps)
      (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff a W1 AccStore))
      (s, mem) tp) in Hp.
    assert (Hpassed : pmp_check (csr_pmp cs) eff a W1 AccStore = true) by exact (Hallow i Hi).
    rewrite Hpassed in Hp.
    assert (Ha : 201326592 <= bv_unsigned a < 201326624).
    { unfold a. rewrite bv_add_Z_unsigned.
      change (bv_unsigned pa) with 201326592.
      rewrite bv_wrap_small by (clear - Hi Hidx Hwidth; unfold bv_modulus; lia).
      clear - Hi Hidx Hwidth. lia. }
    destruct (sail_sig_version_region_mmio_write_flag a s mem Ha Hid) as (tm & Hm).
    exists tp, tm. split; assumption. }
  assert (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs physical]. reflexivity. }

  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    fault 1 eff AccStore Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (tp & Hp).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr fault) 1 (ST.Store ST.Data) ps)
    (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff fault W1 AccStore))
    (s, mem) tp) in Hp.
  rewrite Hdeny_bit in Hp.
  change (fault = bv_add_Z pa denied) in Haddr.
  assert (Hfaultaddr : @add_vec_int 64 pa (denied * 1) = fault).
  { rewrite Z.mul_1_r, sail_scalar_address_offset. symmetry. exact Haddr. }
  assert (Hp_at_offset : sail_run handle
    (Sail.pmpCheck (ST.Physaddr (@add_vec_int 64 pa (denied * 1))) 1 (ST.Store ST.Data) ps)
    (s, mem) (Some (ST.E_SAMO_Access_Fault tt)) (s, mem) tp).
  { rewrite Hfaultaddr. exact Hp. }
  destruct (sail_scalar_mmio_announce_first_pmp_fault handle Hnoextra width count 1
    ps ST.PBMT_PMA pa (s, mem) split_info (tpma ++ []) denied (ST.E_SAMO_Access_Fault tt) tp
    Hidx Hpriority Hshape Hp_at_offset Hchunks) as (tea & Hea).
  cbv beta iota zeta in Hea. rewrite Hfaultaddr in Hea.
  now exists tea.
Qed.
