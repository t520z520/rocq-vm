(** * Generated physical read of the final boot ROM word *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv MemComposition
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessPmaRangeComposition ScalarAccessGeometry ScalarAccessExecuteStore
  ScalarAccessPmpScan Sv39EquivPmpScan ScalarAccessTranslatedRamRead
  ScalarAccessBoardClintWordCheckedRead ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  Bitfield ScalarAccessReadRam ScalarAccessReadLoop ScalarAccessReadPacking
  ScalarAccessBoardExactPmaTranslatedBootRomEndLoadSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Definition pa : paddr := scalar_boot_rom_end_load_pa.
Local Definition value (sys : SysState) : mword 32 :=
  Z_to_bv 32 (little_endian_to_bv 8 (scalar_boot_rom_end_load_bytes sys)).

Local Lemma scalar_boot_rom_not_clint sys s :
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

Local Lemma scalar_boot_rom_read_not_mmio sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists trace, sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) 4)
    (s, mem) false (s, mem) trace.
Proof.
  intros mem Hhart Hhtif.
  destruct (scalar_boot_rom_not_clint sys s Hhart) as (tcl & Hcl).
  eexists. unfold Sail.within_mmio_readable, ST.Defs.or_boolM.
  change (Sail.get_config_rvfi tt) with false.
  eapply sail_run_bind with (v := false); [exact Hcl|].
  cbn beta iota zeta.
  change (Sail.within_sig (ST.Physaddr pa) 4) with (ST.returnM false).
  eapply sail_run_bind with (v := false); [constructor|].
  cbn beta iota zeta.
  unfold Sail.within_htif_readable, Sail.within_htif_writable, ST.Defs.or_boolM, ST.Defs.and_boolM.
  eapply SailRunNext; [reflexivity|]. cbn beta iota zeta. rewrite Hhtif.
  constructor.
Qed.

Local Lemma scalar_boot_rom_read_memory sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  exists trace, sail_run handle
    (Sail.read_ram ST.Read_plain (ST.Load ST.Data) (ST.Physaddr pa) 4 false)
    (s, mem) (value sys, tt) (s, mem) trace.
Proof.
  intro mem.
  assert (Hreply : handle _ (SI.MemRead (scalar_ram_read_request pa 4)) (s, mem) =
    Some (inl (value sys, Z_to_bv 0 0), (s, mem))).
  { change (sail_physical_effects board _ (SI.MemRead (scalar_ram_read_request pa 4))
      (s, mem) = Some (inl (value sys, Z_to_bv 0 0), (s, mem))).
    rewrite (sail_physical_load_replies board s mem
      (scalar_ram_read_request pa 4) W4 RData false eq_refl eq_refl).
    reflexivity. }
  pose proof (sail_from_bytes_le_scalar_count 4 ltac:(clear; lia)) as Hroundtrip.
  unfold Sail.read_ram, Sail.__id.
  eexists. econstructor; [exact Hreply|].
  cbn beta iota zeta. unfold value. rewrite Hroundtrip. constructor.
Qed.

Theorem scalar_exact_board_boot_rom_end_load_physical cs eff sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  exists trace, sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
    (ST.Physaddr pa) 4 false false false) (s, mem) (Values.Ok (value sys)) (s, mem) trace.
Proof.
  intros mem Hhart Hregions Hhtif Hpmp Hlegal Hallow.
  destruct (scalar_boot_rom_read_not_mmio sys s Hhart Hhtif) as (tmmio & Hmmio).
  destruct (scalar_boot_rom_read_memory sys s) as (tread & Hread).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000)
    by (split; [reflexivity|apply Z.le_refl]).
  assert (Hwidth : 0 < 4 <= 8) by (clear; lia).
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) 4 = true) by reflexivity.
  assert (Hsource : pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0) pa 4 AccLoad false false =
      Some pma_rom_attrs) by reflexivity.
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
  destruct (sail_checked_scalar_ram_read_from_chunks handle ltac:(intros T e [regs physical]; reflexivity)
      4 0 4 (pmp_sail_priv eff) ST.PBMT_PMA pa (s, mem)
      (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0) (tpma ++ [])
      (scalar_read_piece 1 4 (value sys)) Hpriority Hsplit) as (trace & Hchecked).
  { intros i Hi. assert (Hi0 : i = 0) by (clear -Hi; lia). subst i.
    change (@add_vec_int 64 pa (0 * 4)) with pa.
    exists tpmp, tmmio, tread. split; [exact Hpmp_run|]. split; [exact Hmmio|].
    unfold scalar_read_piece.
    change (bv_extract 0 32 (value sys)) with (@bv_extract 32 0 32 (value sys)).
    now rewrite extract_all. }
  rewrite (scalar_read_accumulate_consecutive 0 4 _ (value sys)) in Hchecked
    by (clear; lia).
  rewrite autocast_refl in Hchecked.
  exists trace. now apply sail_mem_read_from_checked_scalar.
Qed.
