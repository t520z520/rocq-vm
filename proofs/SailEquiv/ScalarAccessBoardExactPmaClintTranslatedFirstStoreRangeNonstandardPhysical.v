(** * Generated CLINT rejection of an aligned nonstandard first store range *)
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
  ScalarAccessWriteLoop ScalarAccessPmaRangeComposition ScalarAccessGeometry ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNarrowCheckedRead
  ScalarAccessBoardExactPmaClintSplitWindowPhysical
  ScalarAccessBoardExactPmaClintNarrowWindowPhysical
  ScalarAccessBoardExactPmaClintWordOddOffsetStoreFault ScalarAccessBoardExactPmaClintW8SecondPmpStore
  ScalarAccessBoardExactPmaClintFirstStoreChunkPhysical.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma scalar_clint_nonstandard_mmio_write pa width (data : mword (8 * width)) sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  scalar_clint_window pa width ->
  (width =? 4) = false ->
  (width =? 8) = false ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tf tr,
    sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) width)
      (s, mem) true (s, mem) tf /\
    sail_run handle (Sail.mmio_write (ST.Physaddr pa) width data)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) tr.
Proof.
  intros mem Hrange Hfour Height Hhart.
  destruct (scalar_clint_window_within pa width s Hrange Hhart) as (tf & Hwithin).
  assert (Hdevice : exists trace, sail_run (with_registers reject_effects)
    (Sail.mmio_write (ST.Physaddr pa) width data)
    s (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) s trace).
  { eexists. unfold Sail.mmio_write. eapply sail_run_bind; [exact Hwithin|].
    cbn beta iota. unfold Sail.clint_store.
    do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
    unfold Sail.__id. rewrite Hfour, Height. cbn [orb].
    rewrite !Bool.andb_false_r. constructor. }
  destruct Hdevice as (tr & Hdevice). exists (tf ++ []), tr. split.
  - unfold Sail.within_mmio_writable.
    cbn [Sail.get_config_rvfi]; unfold ST.Defs.or_boolM at 1.
    eapply sail_run_bind.
    + eapply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical; exact Hwithin.
    + cbn beta iota zeta. constructor.
  - now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.

Theorem scalar_exact_board_clint_first_range_nonstandard_physical_store_fault
    pa len (data : mword (8 * Z.of_nat len)) cs eff sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ps := pmp_sail_priv eff in
  (1 <= len <= 8)%nat ->
  scalar_clint_window pa (Z.of_nat len) ->
  scalar_aligned_odd_range pa len = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  (exists trace,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) (Z.of_nat len) ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace) \/
  (exists tea twrite,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) (Z.of_nat len) ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run handle (Sail.checked_mem_write (ST.Physaddr pa) (Z.of_nat len) data
      (ST.Store ST.Data) ST.PBMT_PMA ps tt false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) twrite).
Proof.
  intros mem ps Hlen Hrange Hodd Hregions Hpmp Hlegal Hhart.
  unfold scalar_aligned_odd_range in Hodd.
  apply Bool.andb_true_iff in Hodd as [Hrem Hwidth].
  apply Z.eqb_eq in Hrem.
  assert (Hfour : (Z.of_nat len =? 4) = false).
  { apply Z.eqb_neq. intro H. rewrite H in Hwidth. discriminate. }
  assert (Height : (Z.of_nat len =? 8) = false).
  { apply Z.eqb_neq. intro H. rewrite H in Hwidth. discriminate. }
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) (Z.of_nat len) = true).
  { unfold Sail.is_aligned_paddr. rewrite ScalarAccessGeometry.scalar_uint64.
    apply Z.eqb_eq. now rewrite Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pa); lia). }
  set (addr := ST.Physaddr pa).
  set (info := ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0).
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa (Z.of_nat len)
    ltac:(split; [reflexivity | apply Z.le_refl]) Hregions ltac:(clear - Hlen; lia)) as (tpma & Hsail).
  assert (Hpma : pma_check_range
      (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
      pa (Z.of_nat len) AccStore false false = Some pma_mmio_attrs).
  { apply scalar_clint_window_pma; [clear - Hlen; lia | exact Hrange | now right]. }
  cbv beta iota zeta in Hsail. rewrite Hpma, Halign in Hsail.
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
  pose proof (sail_scalar_cannot_split pa (Z.of_nat len) 0) as Hsplit.
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa (Z.of_nat len) eff AccStore Hpmp Hlegal ltac:(clear - Hlen; unfold bv_modulus; lia))
    as (tpmp & Hpmp_run).
  set (allowed := pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa) (Z.of_nat len)
    AccStore all_pmp_indices).
  assert (Hpmp_exact : forall allowed',
      allowed = allowed' ->
      sail_run handle (Sail.pmpCheck (ST.Physaddr pa) (Z.of_nat len) (ST.Store ST.Data) ps)
        (s, mem) (scalar_pmp_result AccStore allowed') (s, mem) tpmp).
  { intros allowed' <-. exact Hpmp_run. }
  destruct allowed eqn:Hallow.
  - right.
    pose proof (Hpmp_exact true ltac:(first [exact eq_refl | exact Hallow])) as Hpmp_allowed.
    destruct (scalar_clint_nonstandard_mmio_write pa (Z.of_nat len)
      (@scalar_write_chunk (Z.of_nat len) (Z.of_nat len) data 0) sys s
      Hrange Hfour Height Hhart) as (tmmio & tdevice & Hmmio & Hdevice).
    pose proof (ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero pa) as Hzero.
    assert (Hchunk : forall i : Z, 0 <= i < 1 ->
      let candidate := ST.Physaddr (@add_vec_int 64 pa (i * Z.of_nat len)) in
      exists tp tm,
        sail_run handle (Sail.pmpCheck candidate (Z.of_nat len) (ST.Store ST.Data) ps)
          (s, mem) None (s, mem) tp /\
        sail_run handle (Sail.within_mmio_writable candidate (Z.of_nat len))
          (s, mem) true (s, mem) tm).
    { intros i Hi candidate. assert (i = 0) by (clear - Hi; lia). subst i.
      unfold candidate. rewrite Z.mul_0_l, Hzero.
      exists tpmp, tmmio. exact (conj Hpmp_allowed Hmmio). }
    destruct (sail_scalar_mmio_announce_from_chunks handle
      ltac:(intros T e [regs physical]; reflexivity) (Z.of_nat len) 0 (Z.of_nat len)
      ps ST.PBMT_PMA pa (s, mem) info (tpma ++ []) Hpriority Hsplit Hchunk) as (tea & Hea).
    destruct (sail_clint_checked_first_write_fault pa sys s ps (Z.of_nat len)
      1 (Z.of_nat len) info data (tpma ++ []) tpmp tmmio tdevice
      ltac:(split; [apply Z.le_refl | now vm_compute]) Hpriority Hsplit Hpmp_allowed Hmmio Hdevice) as (twrite & Hwrite).
    exists tea, twrite. exact (conj Hea Hwrite).
  - left.
    pose proof (Hpmp_exact false ltac:(first [exact eq_refl | exact Hallow])) as Hpmp_denied.
    destruct (sail_scalar_mmio_announce_first_pmp_fault handle
      ltac:(intros T e [regs physical]; reflexivity) (Z.of_nat len) 0 (Z.of_nat len)
      ps ST.PBMT_PMA pa (s, mem) info (tpma ++ []) 0
      (ST.E_SAMO_Access_Fault tt) tpmp ltac:(clear - Hlen; lia) Hpriority Hsplit
      ltac:(cbv beta iota zeta; rewrite Z.mul_0_l,
        ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero; exact Hpmp_denied)
      ltac:(intros i Hi; clear - Hi; lia)) as (tea & Hea).
    cbv beta iota zeta in Hea.
    rewrite Z.mul_0_l, ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero in Hea.
    now exists tea.
Qed.
