(** * Generated SIG rejection of an aligned nonstandard first store range *)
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSigStoreRouteFocused.

Local Lemma scalar_sig_nonstandard_mmio_write len (data : mword (8 * Z.of_nat len)) sys s :
  let pa := scalar_board_sig_version_write_pa_focused in
  let width := Z.of_nat len in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  (len = 3%nat \/ len = 6%nat) ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tf tr,
    sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) width)
      (s, mem) true (s, mem) tf /\
    sail_run handle (Sail.mmio_write (ST.Physaddr pa) width data)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) tr.
Proof.
  intros pa width mem Hlen Hhart.
  assert (Hclint : exists trace, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr pa) width) s false s trace).
  { eexists. unfold Sail.within_clint.
    change (ST.not Sail.plat_have_clint) with false.
    eapply SailRunNext; [reflexivity|]. cbn beta iota zeta. rewrite Hhart.
    destruct Hlen as [-> | ->]; constructor. }
  destruct Hclint as (tclint & Hclint).
  exists (tclint ++ []), (tclint ++ []). split.
  - unfold Sail.within_mmio_writable, ST.Defs.or_boolM.
    change (Sail.get_config_rvfi tt) with false.
    eapply sail_run_bind with (v := false) (tr1 := tclint) (tr2 := []).
    + exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
        board mem _ _ _ _ _ _ Hclint).
    + cbn beta iota zeta.
      assert (Hsig : Sail.within_sig (ST.Physaddr pa) width = ST.returnM true).
      { destruct Hlen as [-> | ->]; reflexivity. }
      now rewrite Hsig; constructor.
  - eapply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
    unfold Sail.mmio_write.
    eapply sail_run_bind with (tr1 := tclint) (tr2 := []); [exact Hclint|].
    destruct Hlen as [-> | ->]; constructor.
Qed.

Theorem scalar_exact_board_sig_nonstandard_physical_store_fault
    len (data : mword (8 * Z.of_nat len)) cs eff sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let pa := scalar_board_sig_version_write_pa_focused in
  let ps := pmp_sail_priv eff in
  (len = 3%nat \/ len = 6%nat) ->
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
  intros mem pa ps Hlen Hregions Hpmp Hlegal Hhart.
  assert (Hsize : (1 <= len <= 8)%nat) by (destruct Hlen as [-> | ->]; lia).
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) (Z.of_nat len) = true).
  { destruct Hlen as [-> | ->]; reflexivity. }
  set (addr := ST.Physaddr pa).
  set (info := ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0).
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa (Z.of_nat len)
    ltac:(split; [reflexivity | apply Z.le_refl]) Hregions ltac:(clear - Hsize; lia)) as (tpma & Hsail).
  assert (Hpma : pma_check_range
      (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
      pa (Z.of_nat len) AccStore false false = Some pma_mmio_attrs).
  { destruct Hlen as [-> | ->]; reflexivity. }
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
    destruct (scalar_sig_nonstandard_mmio_write len
      (@scalar_write_chunk (Z.of_nat len) (Z.of_nat len) data 0) sys s Hlen Hhart) as (tmmio & tdevice & Hmmio & Hdevice).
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
      (ST.E_SAMO_Access_Fault tt) tpmp ltac:(clear - Hsize; lia) Hpriority Hsplit
      ltac:(cbv beta iota zeta; rewrite Z.mul_0_l,
        ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero; exact Hpmp_denied)
      ltac:(intros i Hi; clear - Hi; lia)) as (tea & Hea).
    cbv beta iota zeta in Hea.
    rewrite Z.mul_0_l, ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero in Hea.
    now exists tea.
Qed.
