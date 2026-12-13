(** * Generated CLINT load range first-chunk faults *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus SailScalarPhysicalBusEmbed HartStateEquiv PmpEquiv
  ScalarAccessPmpScan Sv39EquivPmpScan ScalarAccessReadPmpFault ScalarAccessReadFirstMmioFault
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessPmaRangeComposition ScalarAccessGeometry ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNarrowCheckedRead
  ScalarAccessBoardExactPmaClintSplitWindowPhysical
  ScalarAccessBoardExactPmaClintNarrowWindowPhysical ScalarAccessBoardExactPmaClintAlignedRejectedDecoder.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_clint_first_range_physical_load_fault
    pa len cs eff sys s :
  let chunk := scalar_uniform_width pa len in
  let count := (len / width_bytes chunk)%nat in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ps := pmp_sail_priv eff in
  (1 <= len <= 8)%nat ->
  scalar_clint_window pa (Z.of_nat len) ->
  scalar_aligned_odd_range pa len = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  (pmp_check (csr_pmp cs) eff pa chunk AccLoad = true ->
    scalar_clint_native_register_rejected pa chunk) ->
  exists trace,
    sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA ps
      (ST.Physaddr pa) (Z.of_nat len) false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros chunk count mem ps Hlen Hrange Hnative Hregions Hpmp Hlegal Hhart Hreject.
  set (addr := ST.Physaddr pa).
  set (aligned := Sail.is_aligned_paddr addr (Z.of_nat len)).
  set (granule := if aligned then ST.CannotSplit else ST.CanSplit).
  set (info := ST.Build_Phys_Mem_Access_Info granule 0).
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s false pa (Z.of_nat len)
    ltac:(lia) Hregions ltac:(lia)) as (tpma & Hsail).
  assert (Hpma : pma_check_range
      (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
      pa (Z.of_nat len) AccLoad false false = Some pma_mmio_attrs).
  { apply scalar_clint_window_pma; [lia | exact Hrange | now left]. }
  cbv beta iota zeta in Hsail. rewrite Hpma in Hsail.
  change (sail_run (with_registers reject_effects)
    (Sail.pmaCheck addr (Z.of_nat len) (ST.Load ST.Data) ST.PBMT_PMA false)
    s (Values.Ok info) s tpma) in Hsail.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail) as Hphysical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA ps addr (Z.of_nat len) false)
    (s, mem) (Values.Ok info) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hphysical | constructor]. }
  pose proof (sail_scalar_native_width_agrees pa len Hlen Hnative) as Hnative_split.
  cbv zeta in Hnative_split. fold count chunk in Hnative_split.
  assert (Hsplit :
    Sail.split_misaligned addr (Z.of_nat len) 0 granule =
    ST.returnM (Z.of_nat count, width_bytes_Z chunk)).
  { unfold granule, aligned, addr.
    destruct (Sail.is_aligned_paddr (ST.Physaddr pa) (Z.of_nat len)) eqn:Halign;
      [|exact Hnative_split].
    unfold Sail.is_aligned_paddr in Halign. cbn beta iota zeta in Halign.
    unfold Sail.split_misaligned in *.
    rewrite Halign in Hnative_split |- *. exact Hnative_split. }
  pose proof (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_width_range chunk)
    as Hsize.
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa (width_bytes_Z chunk) eff AccLoad Hpmp Hlegal ltac:(unfold bv_modulus; lia))
    as (tpmp & Hpmp_run).
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z chunk) (ST.Load ST.Data) ps)
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) eff pa chunk AccLoad))
    (s, mem) tpmp) in Hpmp_run.

  assert (Hcount : (0 < count)%nat).
  { pose proof (scalar_uniform_width_covers pa len) as Hcover.
    cbv zeta in Hcover. fold chunk count in Hcover.
    destruct count; cbn in Hcover; lia. }
  destruct (pmp_check (csr_pmp cs) eff pa chunk AccLoad) eqn:Hallow.
  - assert (Hchunk : scalar_clint_window pa (width_bytes_Z chunk)).
    { pose proof (scalar_uniform_width_covers pa len) as Hcover.
      cbv zeta in Hcover. fold chunk count in Hcover.
      assert (Hbytes : (width_bytes chunk <= len)%nat).
      { destruct count; cbn in Hcover; [lia|]. nia. }
      unfold scalar_clint_window in *. unfold width_bytes_Z. lia. }
    destruct (ScalarAccessBoardExactPmaClintNarrowWindowPhysical.scalar_clint_narrow_window_mmio_flag
      false pa chunk s mem Hchunk Hhart) as (tmmio & Hmmio).
    destruct (proj1 (scalar_clint_native_rejected_mmio pa chunk (Z_to_bv 64 0) sys s
      Hchunk (Hreject eq_refl) Hhart)) as (tread & Hread).
    pose proof (ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero pa) as Hzero.
    destruct (sail_checked_scalar_read_first_mmio_fault handle
      ltac:(intros T e [regs physical]; reflexivity) (Z.of_nat len) (Z.of_nat count)
      (width_bytes_Z chunk) ps ST.PBMT_PMA pa (s, mem) info (tpma ++ []) tpmp tmmio tread
      ltac:(lia) Hpriority Hsplit
      ltac:(rewrite Hzero; exact Hpmp_run)
      ltac:(rewrite Hzero; exact Hmmio)
      ltac:(rewrite Hzero; exact Hread)) as (trace & Hchecked).
    exists trace. now apply sail_mem_read_clint_from_checked_fault.
  - destruct count as [|more]; [lia|].
    destruct (sail_checked_scalar_ram_read_first_pmp_fault handle
      ltac:(intros T e [regs physical]; reflexivity) (Z.of_nat len) more (width_bytes_Z chunk)
      ps ST.PBMT_PMA pa (s, mem) info (tpma ++ []) 0
      (ST.E_Load_Access_Fault tt) tpmp (fun _ => Z_to_bv (Z.to_N (8 * width_bytes_Z chunk)) 0)
      ltac:(lia) Hpriority Hsplit
      ltac:(cbn beta zeta; rewrite Z.mul_0_l,
        ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero; exact Hpmp_run)
      ltac:(intros i Hi; lia)) as (trace & Hchecked).
    cbn beta zeta in Hchecked.
    rewrite Z.mul_0_l, ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero in Hchecked.
    exists trace. now apply sail_mem_read_clint_from_checked_fault.
Qed.
