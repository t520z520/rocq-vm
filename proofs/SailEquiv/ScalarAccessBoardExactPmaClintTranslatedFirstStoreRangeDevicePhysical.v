(** * Generated first translated CLINT range store rejects the first physical chunk *)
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintFirstStoreChunkPhysical
  ScalarAccessBoardExactPmaClintW8FirstWordFaultPhysical.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_clint_first_range_store_device_fault
    pa len (data : mword (8 * Z.of_nat len)) cs priv sys s :
  let chunk := scalar_uniform_width pa len in
  let count := (len / width_bytes chunk)%nat in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  (1 <= len <= 8)%nat ->
  scalar_clint_window pa (Z.of_nat len) ->
  scalar_aligned_odd_range pa len = false ->
  scalar_clint_native_register_rejected pa chunk ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (forall i, (i < count)%nat ->
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (Z.of_nat i * width_bytes_Z chunk)) chunk AccStore = true) ->
  exists tea twrite,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) (Z.of_nat len) ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run handle (Sail.checked_mem_write (ST.Physaddr pa) (Z.of_nat len) data
      (ST.Store ST.Data) ST.PBMT_PMA ps tt false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) twrite.
Proof.
  intros chunk count mem eff ps Hlen Hrange Hnative Hreject Hhart Hregions Hpmp Hlegal Hallow.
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
  assert (Hcount : (1 <= count <= 8)%nat).
  { pose proof (scalar_uniform_width_covers pa len) as Hcover.
    cbv zeta in Hcover. fold chunk count in Hcover.
    destruct chunk; cbv [width_bytes] in Hcover; lia. }
  assert (Hchunks : forall i, 0 <= i < Z.of_nat count ->
    let candidate := ST.Physaddr (@add_vec_int 64 pa (i * width_bytes_Z chunk)) in
    exists tp tm,
      sail_run handle (Sail.pmpCheck candidate (width_bytes_Z chunk) (ST.Store ST.Data) ps)
        (s, mem) None (s, mem) tp /\
      sail_run handle (Sail.within_mmio_writable candidate (width_bytes_Z chunk))
        (s, mem) true (s, mem) tm).
  { intros i Hi candidate. unfold candidate. rewrite sail_scalar_address_offset.
    destruct (Hperm (bv_add_Z pa (i * width_bytes_Z chunk))) as (tp & Hp).
    pose proof (Hallow (Z.to_nat i) ltac:(lia)) as Hpmp_chunk.
    rewrite Z2Nat.id in Hpmp_chunk by lia. rewrite Hpmp_chunk in Hp. cbn in Hp.
    destruct (ScalarAccessBoardExactPmaClintNarrowWindowPhysical.scalar_clint_narrow_window_mmio_flag
      true (bv_add_Z pa (i * width_bytes_Z chunk)) chunk s mem (Hchunk_range i Hi) Hhart)
      as (tm & Hm).
    exists tp, tm. exact (conj Hp Hm). }
  assert (Hfirst : scalar_clint_window pa (width_bytes_Z chunk)).
  { pose proof (Hchunk_range 0 ltac:(lia)) as Hfirst.
    now rewrite Z.mul_0_l, bv_add_Z_0 in Hfirst. }
  assert (Hwrite : exists trace,
    sail_run handle
      (Sail.mmio_write (ST.Physaddr pa) (width_bytes_Z chunk)
        (@scalar_write_chunk (Z.of_nat len) (width_bytes_Z chunk) data 0))
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace).
  { pose proof (proj1 (scalar_clint_window_native_register_rejection pa chunk Hfirst) Hreject)
      as Hdecode.
    destruct chunk.
    - exact (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_mmio_reject_write
        pa W1 _ sys s (or_introl eq_refl) Hfirst Hhart).
    - exact (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_mmio_reject_write
        pa W2 _ sys s (or_intror eq_refl) Hfirst Hhart).
    - exact (proj2 (scalar_clint_w4_rejected_mmio pa _ s mem Hfirst Hdecode Hhart)).
    - exact (proj2 (scalar_clint_w8_rejected_mmio pa _ s mem Hfirst Hdecode Hhart)). }
  destruct Hwrite as [td Hd].
  destruct count as [|more]; [lia|].
  destruct (sail_scalar_mmio_announce_from_chunks handle
    ltac:(intros T e [regs physical]; reflexivity) (Z.of_nat len) more (width_bytes_Z chunk)
    ps ST.PBMT_PMA pa (s, mem) info (tpma ++ []) Hpriority Hsplit Hchunks) as (tea & Hea).
  destruct (Hchunks 0 ltac:(lia)) as (tpl & tml & Hpl & Hml).
  cbv beta iota zeta in Hpl, Hml.
  rewrite Z.mul_0_l, !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero in Hpl, Hml.
  destruct (sail_clint_checked_first_write_fault pa sys s ps (Z.of_nat len)
    (Z.of_nat (Datatypes.S more)) (width_bytes_Z chunk) info data (tpma ++ []) tpl tml td
    ltac:(lia) Hpriority Hsplit Hpl Hml Hd) as (twrite & Hresult).
  exists tea, twrite. exact (conj Hea Hresult).
Qed.
