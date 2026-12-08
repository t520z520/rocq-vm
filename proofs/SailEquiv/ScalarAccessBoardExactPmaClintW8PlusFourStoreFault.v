(** * Two-chunk generated checked SD writes for the CLINT timer prefix *)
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
  ScalarAccessBoardExactPmaClintWordOddOffsetStoreFault ScalarAccessExecuteStore ScalarAccessGeometry
  ScalarAccessMmioStoreWidth ScalarAccessWriteLoop MemMisalignedMacro ScalarAccessBoardExactPmaBareDeviceStore.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintW8PlusFourLoadSource ScalarAccessBoardExactPmaClintW8PlusFourStoreSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma scalar_clint_w8_plus_four_store_device_rejects target sys s (data : word32) :
  let pa := ST.Physaddr (scalar_clint_w8_plus_four_fault_addr target) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tmmio tread,
    sail_run handle (Sail.within_mmio_writable pa 4) (s, mem) true (s, mem) tmmio /\
    sail_run handle (Sail.mmio_write pa 4 data)
      (s, mem) (Values.Err (pa, ST.E_SAMO_Access_Fault tt)) (s, mem) tread.
Proof.
  intros pa mem Hhart.
  assert (Hwithin : exists trace, sail_run (with_registers reject_effects)
    (Sail.within_clint pa 4) s true s trace).
  { unfold Sail.within_clint. change (negb Sail.plat_have_clint) with false.
    eexists. eapply SailRunNext; [reflexivity|]. cbn beta zeta. rewrite Hhart.
    unfold pa, scalar_clint_w8_plus_four_fault_addr. destruct target as [[|]|]; constructor. }
  destruct Hwithin as (twithin & Hwithin).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hwithin) as Hphysical.
  assert (Hread : exists trace, sail_run (with_registers reject_effects)
    (Sail.mmio_write pa 4 data)
    s (Values.Err (pa, ST.E_SAMO_Access_Fault tt)) s trace).
  { eexists. unfold Sail.mmio_read. eapply sail_run_bind; [exact Hwithin|].
    cbn beta iota. unfold Sail.clint_store.
    do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
    unfold pa, scalar_clint_w8_plus_four_fault_addr. destruct target as [[|]|]; constructor. }
  destruct Hread as (tread & Hread).
  exists (twithin ++ []), tread. split.
  - unfold Sail.within_mmio_writable. cbn [Sail.get_config_rvfi]. unfold ST.Defs.or_boolM at 1.
    eapply sail_run_bind; [exact Hphysical|]. cbn beta iota zeta. constructor.
  - now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.

Local Lemma scalar_clint_w8_plus_four_checked_store_fault pa fault sys s middle priv info
    tpma tpmp tmmio tread (data : mword (8 * 8))
    (first : Values.result bool (ST.physaddr * ST.ExceptionType)) :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let addr := ST.Physaddr pa in
  let next := ST.Physaddr (bv_add_Z pa 4) in
  let err := (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt) in
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA priv addr 8 false)
    (s, mem) (Values.Ok info) (s, mem) tpma ->
  Sail.split_misaligned addr 8 (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (2, 4) ->
  sail_run handle (Sail.pmpCheck addr 4 (ST.Store ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run handle (Sail.within_mmio_writable addr 4) (s, mem) true (s, mem) tmmio ->
  sail_run handle (Sail.mmio_write addr 4 (@scalar_write_chunk 8 4 data 0)) (s, mem) first (middle, mem) tread ->
  (match first with
   | Values.Err first_fault => first_fault = err
   | Values.Ok value =>
       value = true /\
       exists tnext_pmp tnext_mmio tnext_read,
         sail_run handle (Sail.pmpCheck next 4 (ST.Store ST.Data) priv)
           (middle, mem) None (middle, mem) tnext_pmp /\
         sail_run handle (Sail.within_mmio_writable next 4) (middle, mem) true (middle, mem) tnext_mmio /\
         sail_run handle (Sail.mmio_write next 4 (@scalar_write_chunk 8 4 data 1))
           (middle, mem) (Values.Err err) (middle, mem) tnext_read
   end) ->
  exists trace, sail_run handle
    (Sail.checked_mem_write addr 8 data (ST.Store ST.Data) ST.PBMT_PMA priv tt false false false)
    (s, mem) (Values.Err err) (middle, mem) trace.
Proof.
  intros mem addr next err Hpma Hsplit Hpmp Hmmio Hread Hcontinue.
  destruct first as [value | first_fault].
  - destruct Hcontinue as (-> & tpmp1 & tmmio1 & tread1 & Hpmp1 & Hmmio1 & Hread1).
    eexists. unfold Sail.checked_mem_write.
    eapply run_lift_then_catch; [intros T e [regs physical]; reflexivity | exact Hpma |].
    cbn beta iota zeta. rewrite mr_bind_return.
    rewrite Hsplit, mr_lift_return, mr_bind_return.
    cbn beta iota zeta.
    cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.write_kind_of_flags].
    rewrite mr_lift_return, mr_bind_return.
    cbn beta iota zeta.
    cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
    rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
    cbn [Sail.bits_of_physaddr]. change (0 * 4) with 0.
    rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
    eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hpmp |].
    cbn beta iota zeta. rewrite mr_seq_return.
    eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hmmio |].
    cbn beta iota zeta.
    eapply ScalarAccessMmioStoreWidth.scalar_mmio_run_lift_then_catch4;
      [intros T e [regs physical]; reflexivity | exact Hread |].
    cbn beta iota zeta. try rewrite mr_bind_return.
    try change (if 0 =? 2 - 1 then (true, 0) else (false, 0 + 1)) with (false, 1).
    cbn beta iota zeta. try rewrite mr_bind_return.
    cbn beta iota zeta. rewrite MemMisalignedMacro.untilMT'_unfold.
    cbn beta iota zeta.
    destruct (Z_ge_dec (2 - 1) 0) as [Hge|Hlt]; [|exfalso; lia].
    cbn beta iota zeta.
    try rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
    cbn [Sail.bits_of_physaddr]. change (1 * 4) with 4.
    rewrite ScalarAccessGeometry.sail_scalar_address_offset.
    eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hpmp1 |].
    cbn beta iota zeta. rewrite mr_seq_return.
    eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hmmio1 |].
    cbn beta iota zeta.
    eapply ScalarAccessMmioStoreWidth.scalar_mmio_run_lift_then_catch4;
      [intros T e [regs physical]; reflexivity | exact Hread1 |].
    cbn beta iota zeta.
    cbn [ST.Defs.bind0 ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind].
    constructor.
  - change (first_fault = err) in Hcontinue. subst first_fault. eexists. unfold Sail.checked_mem_write.
    eapply run_lift_then_catch; [intros T e [regs physical]; reflexivity | exact Hpma |].
    cbn beta iota zeta. rewrite mr_bind_return.
    rewrite Hsplit, mr_lift_return, mr_bind_return.
    cbn beta iota zeta.
    cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.write_kind_of_flags].
    rewrite mr_lift_return, mr_bind_return.
    cbn beta iota zeta.
    cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
    rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
    cbn [Sail.bits_of_physaddr]. change (0 * 4) with 0.
    rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
    eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hpmp |].
    cbn beta iota zeta. rewrite mr_seq_return.
    eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hmmio |].
    cbn beta iota zeta.
    eapply ScalarAccessMmioStoreWidth.scalar_mmio_run_lift_then_catch4;
      [intros T e [regs physical]; reflexivity | exact Hread |].
    cbn beta iota zeta.
    cbn [ST.Defs.bind0 ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind].
    constructor.
Qed.

Theorem scalar_exact_board_clint_w8_plus_four_checked_store_fault target
    (source : word64) cs priv tlb sys s :
  let pa := scalar_clint_w8_plus_four_load_addr target in
  let fault := scalar_clint_w8_plus_four_fault_addr target in
  let txns := scalar_clint_w8_plus_four_store_txns target source in
  let written := scalar_clint_w8_plus_four_store_sys target sys source in
  let middle := match target with
    | Some timer => sail_clint_timer_word_store_registers
        (scalar_clint_w8_plus_four_timer_compare timer) true (sys_clint sys) s
        (scalar_store_payload W4 source)
    | None => s end in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_clint_hart_zero (sys_clint sys) s ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = true ->
  exists tea twrite,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 8 ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) 8 (scalar_store_payload W8 source) ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt)) (middle, mem) twrite /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8 (word_to_le_bytes W8 source)
      txns (StoreFault ExcStoreAccessFault fault [] tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) txns sys written /\
    R_clint_hart_zero (sys_clint written) middle.
Proof.
  intros pa fault txns written middle mem eff ps Hhart Hbare Hregions Hclint Hpmp Hlegal Hallow Hafter.
  destruct (scalar_exact_board_clint_w8_plus_four_source_store_fault target source cs priv tlb sys
    Hbare Hallow Hafter) as (Hsource & Hroute).
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa 8
    ltac:(lia) Hregions ltac:(lia)) as (tpma & Hsail_pma).
  pose proof (scalar_clint_w8_plus_four_store_pma target) as Hpma.
  change (pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa 8 AccStore false false = Some pma_mmio_attrs) in Hpma.
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) 8 = false).
  { unfold pa. destruct target as [[|]|]; reflexivity. }
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Halign in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA ps (ST.Physaddr pa) 8 false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 8 0 ST.CanSplit =
    ST.returnM (2, 4)).
  { unfold pa. destruct target as [[|]|]; vm_compute; reflexivity. }
  assert (Hperm : forall regs addr, R_pmp cs regs ->
    pmp_check (csr_pmp cs) eff addr W4 AccStore = true ->
    exists trace, sail_run handle (Sail.pmpCheck (ST.Physaddr addr) 4 (ST.Store ST.Data) ps)
      (regs, mem) None (regs, mem) trace).
  { intros regs addr Htable Hallowed.
    destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs regs (sys_ram sys)
      addr 4 eff AccStore Htable Hlegal ltac:(unfold bv_modulus; vm_compute; split; congruence))
      as (trace & Hrun).
    change (sail_run handle (Sail.pmpCheck (ST.Physaddr addr) 4 (ST.Store ST.Data) ps)
      (regs, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff addr W4 AccStore))
      (regs, mem) trace) in Hrun.
    rewrite Hallowed in Hrun. now exists trace. }
  destruct (Hperm s pa Hpmp Hallow) as (tp0 & Hp0).
  destruct (Hperm s (bv_add_Z pa 4) Hpmp Hafter) as (tp1 & Hp1).
  assert (Hwithin : forall addr, addr = pa \/ addr = bv_add_Z pa 4 ->
    exists trace, sail_run (with_registers reject_effects)
      (Sail.within_clint (ST.Physaddr addr) 4) s true s trace).
  { intros addr [-> | ->]; unfold Sail.within_clint;
      change (negb Sail.plat_have_clint) with false.
    all: eexists; eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart;
      unfold pa; destruct target as [[|]|]; constructor. }
  assert (Hwritable : forall addr, addr = pa \/ addr = bv_add_Z pa 4 ->
    exists trace, sail_run handle (Sail.within_mmio_writable (ST.Physaddr addr) 4)
      (s, mem) true (s, mem) trace).
  { intros addr Ha. destruct (Hwithin addr Ha) as (trace & Hwith).
    exists (trace ++ []). unfold Sail.within_mmio_writable.
    cbn [Sail.get_config_rvfi]. unfold ST.Defs.or_boolM at 1.
    eapply sail_run_bind;
      [eapply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical; exact Hwith
      |cbn beta iota zeta; constructor]. }
  destruct (Hwritable pa (or_introl eq_refl)) as (tm0 & Hm0).
  destruct (Hwritable (bv_add_Z pa 4) (or_intror eq_refl)) as (tm1 & Hm1).
  assert (Hchunks : forall i, 0 <= i < 2 ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * 4)) in
    exists tp tm,
      sail_run handle (Sail.pmpCheck addr 4 (ST.Store ST.Data) ps) (s, mem) None (s, mem) tp /\
      sail_run handle (Sail.within_mmio_writable addr 4) (s, mem) true (s, mem) tm).
  { intros i Hi addr. unfold addr.
    assert (i = 0 \/ i = 1) by lia. destruct H as [-> | ->].
    - change (0 * 4) with 0.
      rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
      exists tp0, tm0. exact (conj Hp0 Hm0).
    - change (1 * 4) with 4. rewrite sail_scalar_address_offset.
      exists tp1, tm1. exact (conj Hp1 Hm1). }
  destruct (sail_scalar_mmio_announce_from_chunks handle ltac:(intros T e [regs physical]; reflexivity)
    8 1 4 ps ST.PBMT_PMA pa (s, mem) _ _ Hpriority Hsplit Hchunks) as (tea & Hea).
  assert (Hchecked : (exists trace, sail_run handle
      (Sail.checked_mem_write (ST.Physaddr pa) 8 (scalar_store_payload W8 source)
        (ST.Store ST.Data) ST.PBMT_PMA ps tt false false false)
      (s, mem) (Values.Err (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt)) (middle, mem) trace) /\
      R_clint_hart_zero (sys_clint written) middle).
  { destruct target as [timer|].
    - set (compare := scalar_clint_w8_plus_four_timer_compare timer).
      assert (Hpa : sail_clint_timer_word_store_pa compare true = pa)
        by (unfold pa, compare; destruct timer; reflexivity).
      assert (Hdata : @scalar_write_chunk 8 4 (scalar_store_payload W8 source) 0 = scalar_store_payload W4 source).
      { rewrite scalar_device_store_payload_w8. reflexivity. }
      destruct (scalar_sail_board_clint_timer_word_write_round 0x80000000 sys s compare true
        (scalar_store_payload W4 source) Hhart Hclint) as (tw0 & Hw0 & _ & Hnew & _).
      cbv beta iota zeta in Hw0.
      rewrite Hpa in Hw0.
      assert (Hframe : forall q, q <> r_mtime -> q <> r_mtimecmp ->
        ST.register_lookup q middle = ST.register_lookup q s).
      { intros q Htime Hcmp. unfold middle, sail_clint_timer_word_store_registers. fold compare.
        destruct compare; apply register_lookup_set_other, register_beq_false_of_neq; assumption. }
      assert (Hhart' : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) middle = Z_to_bv 64 0).
      { rewrite Hframe by discriminate. exact Hhart. }
      assert (Hpmp' : R_pmp cs middle).
      { destruct Hpmp as [Hcfg Haddr]. constructor; intro i; unfold sail_pmpcfg_at, sail_pmpaddr_at in *;
          rewrite Hframe by discriminate; auto. }
      destruct (Hperm middle _ Hpmp' Hafter) as (tp' & Hp').
      destruct (scalar_clint_w8_plus_four_store_device_rejects (Some timer) sys middle
        (@scalar_write_chunk 8 4 (scalar_store_payload W8 source) 1) Hhart') as (tm' & tw' & Hm' & Hw').
      split; [|exact Hnew].
      apply (scalar_clint_w8_plus_four_checked_store_fault pa fault sys s middle ps
        _ _ tp0 tm0 tw0 (scalar_store_payload W8 source) (Values.Ok true)
        Hpriority Hsplit Hp0 Hm0).
      + rewrite Hdata. exact Hw0.
      + split; [reflexivity|]. exists tp', tm', tw'. exact (conj Hp' (conj Hm' Hw')).
    - destruct (scalar_clint_w8_plus_four_store_device_rejects None sys s
        (@scalar_write_chunk 8 4 (scalar_store_payload W8 source) 0) Hhart) as (tm & tw & Hm & Hw).
      split; [|exact Hclint].
      exact (scalar_clint_w8_plus_four_checked_store_fault pa fault sys s middle ps
        _ _ tp0 tm0 tw (scalar_store_payload W8 source)
        (Values.Err (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt))
        Hpriority Hsplit Hp0 Hm0 Hw eq_refl). }
  destruct Hchecked as ((tw & Hw) & Hrel).
  exists tea, (tw ++ []). split; [exact Hea|].
  split; [|exact (conj Hsource (conj Hroute Hrel))].
  unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
  eapply sail_run_bind; [exact Hw |]. cbn beta iota zeta. constructor.
Qed.
