(** * Generated narrow split CLINT store announcement stops at the first PMP denial *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  HartStateEquiv PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan EcallEbreakEquiv
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaAddresses ScalarAccessPmaRangeComposition
  ScalarAccessBoardClintWordStoreRoute ClintEquiv_TimerW4Store ClintEquiv_Profile SailIrqUpdate
  ScalarAccessBoardExactPmaClintWordOddOffsetStoreFault ScalarAccessExecuteStore ScalarAccessGeometry ScalarAccessSourceGeometry
  ScalarAccessMmioStoreWidth ScalarAccessWriteLoop ScalarAccessWriteAnnounce MemMisalignedMacro ScalarAccessBoardExactPmaBareDeviceStore.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintNarrowWindowPhysical
  ScalarAccessBoardExactPmaClintSplitWindowSource
  ScalarAccessBoardExactPmaClintSplitWindowPhysical
  ScalarAccessBoardExactPmaClintW8SecondPmpStore
  ScalarAccessBoardExactPmaClintNarrowSplitPmpStoreSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_clint_narrow_split_store_pmp_fault
    pa w chunk denied (source : word64) cs priv tlb sys s :
  let fault := bv_add_Z pa (Z.of_nat denied * width_bytes_Z chunk) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  scalar_clint_window_narrow_split pa w chunk ->
  (denied < scalar_clint_window_split_count w chunk)%nat ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (forall i, (i < denied)%nat ->
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (Z.of_nat i * width_bytes_Z chunk)) chunk AccStore = true) ->
  pmp_check (csr_pmp cs) eff fault chunk AccStore = false ->
  exists trace,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) (width_bytes_Z w) ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt)) (s, mem) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w source)
      [] (StoreFault ExcStoreAccessFault fault [] tlb).
Proof.
  intros fault mem eff ps Hscope Hidx Hhart Hbare Hregions Hpmp Hlegal Hbefore Hafter.
  pose proof Hscope as (_ & _ & Hrange & Halign & _).
  destruct (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_sail_pma
    pa w true ps s mem Hrange Halign Hregions) as (tpma & Hpriority).
  pose proof (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_sail_shape
    pa w chunk Hscope) as Hsplit.
  pose proof (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_width_range chunk)
    as Hsize.
  assert (Hperm : forall addr, exists trace,
    sail_run handle (Sail.pmpCheck (ST.Physaddr addr) (width_bytes_Z chunk) (ST.Store ST.Data) ps)
    (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff addr chunk AccStore))
    (s, mem) trace).
  { intro addr.
    exact (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
      addr (width_bytes_Z chunk) eff AccStore Hpmp Hlegal ltac:(unfold bv_modulus; lia)). }
  destruct (Hperm fault) as (tdenied & Hdenied). rewrite Hafter in Hdenied.
  destruct (scalar_clint_window_split_count w chunk) as [|more] eqn:Hcount; [lia|].
  edestruct (sail_scalar_mmio_announce_first_pmp_fault handle
    ltac:(intros T e [regs physical]; reflexivity) (width_bytes_Z w) more (width_bytes_Z chunk) ps ST.PBMT_PMA pa
    (s, mem) (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0) tpma
    (Z.of_nat denied) (ST.E_SAMO_Access_Fault tt) tdenied) as (trace & Hrun).
  - lia.
  - exact Hpriority.
  - exact Hsplit.
  - cbn beta iota zeta. rewrite sail_scalar_address_offset. exact Hdenied.
  - intros i Hi. cbn beta iota zeta. rewrite sail_scalar_address_offset.
    assert (Hi_count : 0 <= i < Z.of_nat (scalar_clint_window_split_count w chunk))
      by (rewrite Hcount; lia).
    pose proof (scalar_clint_window_split_chunk_range pa w chunk i Hscope Hi_count) as Hchunk.
    destruct (ScalarAccessBoardExactPmaClintNarrowWindowPhysical.scalar_clint_narrow_window_mmio_flag
      true (bv_add_Z pa (i * width_bytes_Z chunk)) chunk s mem Hchunk Hhart) as (tmmio & Hmmio).
    destruct (Hperm (bv_add_Z pa (i * width_bytes_Z chunk))) as (tcheck & Hcheck).
    pose proof (Hbefore (Z.to_nat i) ltac:(lia)) as Hallow.
    rewrite Z2Nat.id in Hallow by lia. rewrite Hallow in Hcheck.
    exists tcheck, tmmio. exact (conj Hcheck Hmmio).
  - exists trace. split.
    + cbn beta iota zeta in Hrun. rewrite sail_scalar_address_offset in Hrun. exact Hrun.
    + exact (scalar_exact_board_clint_narrow_split_source_store_pmp_fault
        pa w chunk denied source cs priv tlb Hscope ltac:(now rewrite Hcount)
        Hbare Hbefore Hafter).
Qed.
