(** * Generated SIG platform word served before the second word is rejected *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  HartStateEquiv PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan ClintEquiv_Profile
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardExactPmaClintNarrowCheckedRead
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses ScalarAccessPmaRangeComposition
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPmaClintW8PlusFourLoadSource
  ScalarAccessGeometry MemMisalignedMacro ScalarAccessBoardExactPmaClintW8PlusFourLoadFault
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadPhysical
  ScalarAccessBoardExactPmaTranslatedSigPlatformSplitLoadSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultMmio.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_sig_platform_split_load_device_fault_physical cs eff sys s :
  let pa := scalar_sig_platform_load_pa in
  let high := scalar_sig_platform_split_high_pa in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  pmp_check (csr_pmp cs) eff high W4 AccLoad = true ->
  exists trace,
    sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) 8 false false false)
      (s, mem) (Values.Err (ST.Physaddr high, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros pa high mem Hhart Hregions Hpmp Hlegal Hallow Hafter.
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s false pa 8
    ltac:(split; [reflexivity | apply Z.le_refl]) Hregions
    ltac:(split; [reflexivity | apply Z.le_refl])) as (tpma & Hsail_pma).
  assert (Hpma : pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa 8 AccLoad false false = Some pma_mmio_attrs).
  { reflexivity. }
  assert (Haligned_sail : Sail.is_aligned_paddr (ST.Physaddr pa) 8 = false).
  { reflexivity. }
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Haligned_sail in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) 8 false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  assert (Hperm : forall addr, pmp_check (csr_pmp cs) eff addr W4 AccLoad = true ->
    exists trace, sail_run handle
      (Sail.pmpCheck (ST.Physaddr addr) 4 (ST.Load ST.Data) (pmp_sail_priv eff))
      (s, mem) None (s, mem) trace).
  { intros addr Hallowed.
    destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
      addr 4 eff AccLoad Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (trace & Hrun).
    change (sail_run handle
      (Sail.pmpCheck (ST.Physaddr addr) 4 (ST.Load ST.Data) (pmp_sail_priv eff))
      (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) eff addr W4 AccLoad))
      (s, mem) trace) in Hrun.
    rewrite Hallowed in Hrun. now exists trace. }
  destruct (Hperm pa Hallow) as (tpmp & Hpmp0).
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 8 0 ST.CanSplit = ST.returnM (2, 4)).
  { vm_compute; reflexivity. }
  destruct (Hperm high Hafter) as (tpmp1 & Hpmp1).
  destruct (ScalarAccessBoardExactPmaTranslatedSigPlatformLoadPhysical.scalar_sig_platform_read_mmio
    sys s Hhart) as (tmmio0 & tread0 & Hmmio0 & Hread0).
  assert (Hreject : scalar_sig_load_register_rejected high W4).
  { intros _. split; discriminate. }
  destruct (scalar_exact_board_translated_aligned_sig_load_rejected_mmio high W4 sys s
    eq_refl Hreject Hhart) as (tmmio1 & tread1 & Hmmio1 & Hread1).
  assert (Hnext : bv_add_Z pa 4 = high) by reflexivity.
  destruct (ScalarAccessBoardExactPmaClintW8PlusFourLoadFault.scalar_clint_w8_plus_four_checked_load_fault
    pa high sys s (pmp_sail_priv eff) _ _ tpmp tmmio0 tread0 (Values.Ok (Z_to_bv 32 0))
    Hpriority Hsplit Hpmp0 Hmmio0 Hread0
    ltac:(exists tpmp1, tmmio1, tread1; rewrite Hnext; exact (conj Hpmp1 (conj Hmmio1 Hread1))))
    as (trace & Hchecked).
  exists trace. now apply sail_mem_read_clint_from_checked_fault.
Qed.
