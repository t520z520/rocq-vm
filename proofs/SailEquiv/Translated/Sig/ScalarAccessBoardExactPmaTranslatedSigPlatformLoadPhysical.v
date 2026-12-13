(** * Generated physical read of the SIG platform register *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv MemComposition
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessPmaRangeComposition ScalarAccessGeometry ScalarAccessExecuteStore
  ScalarAccessPmpScan Sv39EquivPmpScan ScalarAccessTranslatedRamRead
  ScalarAccessBoardClintWordCheckedRead ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  SigEquiv ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Definition pa : paddr := scalar_sig_platform_load_pa.
Local Definition value : mword 32 := Z_to_bv 32 0.

Local Lemma scalar_sig_platform_not_clint sys s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists trace, sail_run handle (Sail.within_clint (ST.Physaddr pa) 4)
    (s, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) false
    (s, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) trace.
Proof.
  intro Hhart. eexists. unfold Sail.within_clint.
  change (ST.not Sail.plat_have_clint) with false.
  eapply SailRunNext; [reflexivity|]. cbn beta iota zeta. rewrite Hhart.
  constructor.
Qed.

Local Lemma scalar_sig_platform_read_mmio sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tmmio tread,
    sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) 4)
      (s, mem) true (s, mem) tmmio /\
    sail_run handle (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr pa) 4)
      (s, mem) (Values.Ok value) (s, mem) tread.
Proof.
  intros mem Hhart.
  destruct (scalar_sig_platform_not_clint sys s Hhart) as (tcl & Hcl).
  pose proof (proj1 (sail_sig_platform_load (sys_sig sys) s)) as Hsig.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsig) as Hsig_run.
  exists (tcl ++ ([] ++ [])), (tcl ++ ([] ++ [])); split.
  - unfold Sail.within_mmio_readable, ST.Defs.or_boolM.
    change (Sail.get_config_rvfi tt) with false.
    eapply sail_run_bind with (v := false); [exact Hcl|].
    cbn beta iota zeta.
    change (Sail.within_sig (ST.Physaddr pa) 4) with (ST.returnM true).
    eapply sail_run_bind with (v := true); constructor.
  - unfold Sail.mmio_read.
    eapply sail_run_bind with (v := false); [exact Hcl|].
    cbn beta iota zeta.
    change (Sail.within_sig (ST.Physaddr pa) 4) with (ST.returnM true).
    eapply sail_run_bind with (v := true); [constructor|exact Hsig_run].
Qed.

Theorem scalar_exact_board_sig_platform_load_physical cs eff sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  exists trace, sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
    (ST.Physaddr pa) 4 false false false) (s, mem) (Values.Ok value) (s, mem) trace.
Proof.
  intros mem Hhart Hregions Hpmp Hlegal Hallow.
  destruct (scalar_sig_platform_read_mmio sys s Hhart) as (tmmio & tread & Hmmio & Hread).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000)
    by (split; [reflexivity|apply Z.le_refl]).
  assert (Hwidth : 0 < 4 <= 8) by (clear; lia).
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) 4 = true) by reflexivity.
  assert (Hsource : pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0) pa 4 AccLoad false false =
      Some pma_mmio_attrs) by reflexivity.
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s false pa 4
    Hsize Hregions Hwidth) as (tpma & Hsail_pma).
  cbv beta iota zeta in Hsail_pma. rewrite Hsource, Halign in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) 4 false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa 4 eff AccLoad Hpmp Hlegal ltac:(change (0 <= 4 < 18446744073709551616); clear; lia))
    as (tpmp & Hpmp_run).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 4 (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) eff pa W4 AccLoad))
    (s, mem) tpmp) in Hpmp_run.
  rewrite Hallow in Hpmp_run.
  pose proof (sail_split_misaligned_aligned pa W4 0 ST.CannotSplit eq_refl) as Hsplit.
  destruct (sail_checked_mem_read_clint_w4_success handle ltac:(intros T e [regs physical]; reflexivity)
      pa (pmp_sail_priv eff) ST.PBMT_PMA (s, mem)
      (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0) value
      (tpma ++ []) tpmp tmmio tread Halign Hpriority Hsplit Hpmp_run Hmmio Hread)
    as (trace & Hchecked).
  exists trace. now apply sail_mem_read_from_checked_scalar.
Qed.
