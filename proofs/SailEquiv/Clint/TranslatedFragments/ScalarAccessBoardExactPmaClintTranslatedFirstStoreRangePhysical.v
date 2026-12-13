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
  ScalarAccessPmaRangeComposition
  ScalarAccessBoardExactPmaClintW8SecondPmpStore.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_clint_first_range_store_pmp_ea
    pa len denied cs priv sys s :
  let chunk := scalar_uniform_width pa len in
  let count := (len / width_bytes chunk)%nat in
  let fault := bv_add_Z pa (Z.of_nat denied * width_bytes_Z chunk) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  (1 <= len <= 8)%nat ->
  scalar_clint_window pa (Z.of_nat len) ->
  scalar_aligned_odd_range pa len = false ->
  (denied < count)%nat ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (forall i, (i < denied)%nat ->
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (Z.of_nat i * width_bytes_Z chunk)) chunk AccStore = true) ->
  pmp_check (csr_pmp cs) eff fault chunk AccStore = false ->
  exists trace,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) (Z.of_nat len) ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt)) (s, mem) trace.
Proof.
  intros chunk count fault mem eff ps Hlen Hrange Hnative Hidx Hhart Hregions Hpmp Hlegal Hbefore Hafter.
  set (addr := ST.Physaddr pa).
  set (is_aligned := Sail.is_aligned_paddr addr (Z.of_nat len)).
  set (granule := if is_aligned then ST.CannotSplit else ST.CanSplit).
  set (info := ST.Build_Phys_Mem_Access_Info granule 0).
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa (Z.of_nat len)
    ltac:(lia) Hregions ltac:(lia)) as (tpma & Hsail).
  assert (Hpma : pma_check_range
      (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
      pa (Z.of_nat len) AccStore false false = Some pma_mmio_attrs).
  { apply scalar_clint_window_pma; [lia | exact Hrange | now right]. }
  cbv beta iota zeta in Hsail. rewrite Hpma in Hsail.
  change (sail_run (with_registers reject_effects)
    (Sail.pmaCheck addr (Z.of_nat len) (ST.Store ST.Data) ST.PBMT_PMA false)
    s (Values.Ok info) s tpma) in Hsail.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail) as Hphysical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA ps addr (Z.of_nat len) false)
    (s, mem) (Values.Ok info) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hphysical | constructor]. }
  pose proof (sail_scalar_native_width_agrees pa len Hlen Hnative) as Hnative_split.
  cbv zeta in Hnative_split. fold count chunk in Hnative_split.
  assert (Hsplit :
    Sail.split_misaligned addr (Z.of_nat len) 0 granule =
    ST.returnM (Z.of_nat count, width_bytes_Z chunk)).
  { unfold granule, is_aligned, addr.
    destruct (Sail.is_aligned_paddr (ST.Physaddr pa) (Z.of_nat len)) eqn:Halign;
      [|exact Hnative_split].
    unfold Sail.is_aligned_paddr in Halign. cbn beta iota zeta in Halign.
    unfold Sail.split_misaligned in *.
    rewrite Halign in Hnative_split |- *. exact Hnative_split. }
  assert (Hchunk_range : forall i, 0 <= i < Z.of_nat count ->
    scalar_clint_window (bv_add_Z pa (i * width_bytes_Z chunk)) (width_bytes_Z chunk)).
  { intros i Hi.
    pose proof (scalar_uniform_width_covers pa len) as Hcover.
    cbv zeta in Hcover. fold chunk count in Hcover.
    apply (f_equal Z.of_nat) in Hcover. rewrite Nat2Z.inj_mul in Hcover.
    change (Z.of_nat count * width_bytes_Z chunk = Z.of_nat len) in Hcover.
    assert (Hwidth : 0 < width_bytes_Z chunk) by (destruct chunk; cbv [width_bytes_Z width_bytes]; lia).
    assert (Hbound : (i + 1) * width_bytes_Z chunk <= Z.of_nat len).
    { rewrite <- Hcover. apply Z.mul_le_mono_nonneg_r; lia. }
    destruct Hrange as [Hlo Hhi]. unfold scalar_clint_window.
    rewrite bv_add_Z_unsigned, bv_wrap_small.
    - rewrite Z.mul_add_distr_r, Z.mul_1_l in Hbound. nia.
    - change (0 <= bv_unsigned pa + i * width_bytes_Z chunk < 18446744073709551616).
      rewrite Z.mul_add_distr_r, Z.mul_1_l in Hbound. nia. }
  pose proof (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_width_range chunk)
    as Hsize.
  assert (Hperm : forall candidate, exists trace,
    sail_run handle (Sail.pmpCheck (ST.Physaddr candidate) (width_bytes_Z chunk) (ST.Store ST.Data) ps)
    (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff candidate chunk AccStore))
    (s, mem) trace).
  { intro candidate.
    exact (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
      candidate (width_bytes_Z chunk) eff AccStore Hpmp Hlegal ltac:(unfold bv_modulus; lia)). }
  destruct (Hperm fault) as (tdenied & Hdenied). rewrite Hafter in Hdenied.
  destruct count as [|more]; [lia|].
  edestruct (sail_scalar_mmio_announce_first_pmp_fault handle
    ltac:(intros T e [regs physical]; reflexivity) (Z.of_nat len) more (width_bytes_Z chunk) ps ST.PBMT_PMA pa
    (s, mem) info (tpma ++ [])
    (Z.of_nat denied) (ST.E_SAMO_Access_Fault tt) tdenied) as (trace & Hrun).
  - lia.
  - exact Hpriority.
  - exact Hsplit.
  - cbn beta iota zeta. rewrite sail_scalar_address_offset. exact Hdenied.
  - intros i Hi. cbn beta iota zeta. rewrite sail_scalar_address_offset.
    pose proof (Hchunk_range i ltac:(lia)) as Hchunk.
    destruct (ScalarAccessBoardExactPmaClintNarrowWindowPhysical.scalar_clint_narrow_window_mmio_flag
      true (bv_add_Z pa (i * width_bytes_Z chunk)) chunk s mem Hchunk Hhart) as (tmmio & Hmmio).
    destruct (Hperm (bv_add_Z pa (i * width_bytes_Z chunk))) as (tcheck & Hcheck).
    pose proof (Hbefore (Z.to_nat i) ltac:(lia)) as Hallow.
    rewrite Z2Nat.id in Hallow by lia. rewrite Hallow in Hcheck.
    exists tcheck, tmmio. exact (conj Hcheck Hmmio).
  - exists trace.
    cbn beta iota zeta in Hrun. rewrite sail_scalar_address_offset in Hrun. exact Hrun.
Qed.
