(** * Generated split CLINT store announcement denied on its second word *)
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
  ScalarAccessMmioStoreWidth ScalarAccessWriteLoop ScalarAccessWriteAnnounce MemMisalignedMacro ScalarAccessBoardExactPmaBareDeviceStore.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintW8PlusFourLoadSource ScalarAccessBoardExactPmaClintW8PlusFourStoreSource.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintW8SecondPmpSource.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_mmio_announce_loop_first_denied {S} (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    count chunk (priv : ST.Privilege) (pa : paddr) (state : S) denied e tp :
  0 <= denied < count ->
  sail_run handle
    (Sail.pmpCheck (ST.Physaddr (@SailStdpp.Operators_mwords.add_vec_int 64 pa (denied * chunk)))
      chunk (ST.Store ST.Data) priv)
    state (Some e) state tp ->
  (forall i, 0 <= i < denied ->
    let addr := ST.Physaddr (@SailStdpp.Operators_mwords.add_vec_int 64 pa (i * chunk)) in
    exists tcheck tmmio,
      sail_run handle (Sail.pmpCheck addr chunk (ST.Store ST.Data) priv)
        state None state tcheck /\
      sail_run handle (Sail.within_mmio_writable addr chunk) state true state tmmio) ->
  forall dist i limit (a : Acc (Zwf.Zwf 0) limit),
    0 <= i ->
    i + Z.of_nat dist = denied ->
    Z.of_nat dist <= limit ->
    exists trace, sail_run handle
      (ST.Defs.catch_early_return
        (ST.Defs.bind
          (ST.Defs.untilMT' limit (false, i)
            (fun '(finished, _) => ST.Defs.returnR scalar_announce_result finished)
            (scalar_announce_body chunk priv pa (count - 1)) a)
          (fun '(_, _) => ST.Defs.returnR scalar_announce_result (Values.Ok tt))))
      state (Values.Err (ST.Physaddr (@SailStdpp.Operators_mwords.add_vec_int 64 pa (denied * chunk)), e))
      state trace.
Proof.
  intros Hdenied Hfail Hchunk dist.
  induction dist as [|dist IH]; intros i limit a Hstart Hlast Hlimit.
  all: destruct (Z_ge_dec limit 0) as [g|] eqn:Hge; [|lia].
  2: destruct (Hchunk i ltac:(lia)) as (ta & tm & Hp & Hm).
  2: destruct (IH (i + 1) (limit - 1) (ST.Defs._limit_reduces a g)
      ltac:(lia) ltac:(lia) ltac:(lia)) as [trace Hrun].
  all: eexists; rewrite MemMisalignedMacro.untilMT'_unfold, Hge.
  all: unfold scalar_announce_body at 1; cbn beta iota zeta.
  all: rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
  - replace i with denied by lia.
    eapply run_lift_then_catch3; [exact Hnoextra | exact Hfail |].
    cbn beta iota zeta. unfold ST.Defs.bind0.
    cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind].
    constructor.
  - eapply run_lift_then_catch3; [exact Hnoextra | exact Hp |].
    cbn beta iota zeta. unfold ST.Defs.bind0.
    eapply MemMisalignedMacro.run_lift_then_catch4; [exact Hnoextra | exact Hm |].
    cbn beta iota zeta; cbn [negb]; try rewrite mr_bind_return.
    assert (Hdone : (i =? count - 1) = false) by (apply Z.eqb_neq; lia).
    rewrite Hdone.
    cbn [ST.Defs.bind ST.Defs.returnR ST.Defs.returnm ST.Interface.iMon_bind].
    exact Hrun.
Qed.

Theorem sail_scalar_mmio_announce_first_pmp_fault {S} (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    width (more : nat) chunk (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (pa : paddr) (state : S) (info : ST.Phys_Mem_Access_Info) tpma denied e tp :
  let count := Z.of_nat (Datatypes.S more) in
  let address := fun i => ST.Physaddr (@SailStdpp.Operators_mwords.add_vec_int 64 pa (i * chunk)) in
  0 <= denied < count ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) pbmt priv (ST.Physaddr pa) width false)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) width
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (count, chunk) ->
  sail_run handle (Sail.pmpCheck (address denied) chunk (ST.Store ST.Data) priv)
    state (Some e) state tp ->
  (forall i, 0 <= i < denied ->
    exists tcheck tmmio,
      sail_run handle (Sail.pmpCheck (address i) chunk (ST.Store ST.Data) priv)
        state None state tcheck /\
      sail_run handle (Sail.within_mmio_writable (address i) chunk) state true state tmmio) ->
  exists trace, sail_run handle
    (Sail.mem_write_ea (ST.Physaddr pa) width priv (ST.Store ST.Data) pbmt false false false)
    state (Values.Err (address denied, e)) state trace.
Proof.
  intros count address Hidx Hpma Hsplit Hfail Hchunk.
  destruct (scalar_mmio_announce_loop_first_denied handle Hnoextra count chunk priv pa state
    denied e tp Hidx Hfail Hchunk (Z.to_nat denied) 0 count (ST.Defs.Zwf_guarded count)
    ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia) ltac:(rewrite Z2Nat.id by lia; lia)) as [trace Hrun].
  eexists. unfold Sail.mem_write_ea.
  eapply run_lift_then_catch; [exact Hnoextra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.write_kind_of_flags
       Sail.bits_of_physaddr].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta. unfold ST.Defs.untilMT.
  exact Hrun.
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_clint_w8_plus_four_store_second_pmp_fault timer
    (source : word64) cs priv tlb sys s :
  let pa := scalar_clint_w8_plus_four_load_addr (Some timer) in
  let fault := bv_add_Z pa 4 in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = false ->
  exists trace,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 8 ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt)) (s, mem) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8 (word_to_le_bytes W8 source)
      [] (StoreFault ExcStoreAccessFault fault [] tlb).
Proof.
  intros pa fault mem eff ps Hhart Hbare Hregions Hpmp Hlegal Hallow Hafter.
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa 8
    ltac:(lia) Hregions ltac:(lia)) as (tpma & Hsail_pma).
  pose proof (scalar_clint_w8_plus_four_store_pma (Some timer)) as Hpma.
  change (pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa 8 AccStore false false = Some pma_mmio_attrs) in Hpma.
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) 8 = false).
  { unfold pa. destruct timer; reflexivity. }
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
  { unfold pa. destruct timer; vm_compute; reflexivity. }
  assert (Hperm : forall addr, exists trace,
    sail_run handle (Sail.pmpCheck (ST.Physaddr addr) 4 (ST.Store ST.Data) ps)
    (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff addr W4 AccStore))
    (s, mem) trace).
  { intro addr.
    exact (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
      addr 4 eff AccStore Hpmp Hlegal ltac:(unfold bv_modulus; lia)). }
  destruct (Hperm pa) as (tp0 & Hp0). rewrite Hallow in Hp0.
  destruct (Hperm fault) as (tp1 & Hp1). unfold fault in Hp1. rewrite Hafter in Hp1.
  assert (Hwithin : exists trace, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr pa) 4) s true s trace).
  { unfold Sail.within_clint. change (negb Sail.plat_have_clint) with false.
    eexists; eapply SailRunNext; [reflexivity|]. cbn beta zeta. rewrite Hhart.
    unfold pa. destruct timer; constructor. }
  destruct Hwithin as (twithin & Hwithin).
  assert (Hwritable : sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 4)
      (s, mem) true (s, mem) (twithin ++ [])).
  { unfold Sail.within_mmio_writable.
    cbn [Sail.get_config_rvfi]. unfold ST.Defs.or_boolM at 1.
    eapply sail_run_bind;
      [eapply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical; exact Hwithin
      |cbn beta iota zeta; constructor]. }
  edestruct (sail_scalar_mmio_announce_first_pmp_fault handle
    ltac:(intros T e [regs physical]; reflexivity) 8 1 4 ps ST.PBMT_PMA pa (s, mem)
    (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0) (tpma ++ [])
    1 (ST.E_SAMO_Access_Fault tt) tp1)
    as (trace & Hrun).
  - cbn; lia.
  - exact Hpriority.
  - exact Hsplit.
  - cbn beta iota zeta. change (1 * 4) with 4. rewrite sail_scalar_address_offset. exact Hp1.
  - intros i Hi. assert (i = 0) by lia. subst i.
    change (0 * 4) with 0.
    rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
    exists tp0, (twithin ++ []). auto.
  - exists trace. split.
    + cbn beta iota zeta in Hrun.
      change (1 * 4) with 4 in Hrun. rewrite sail_scalar_address_offset in Hrun. exact Hrun.
    + exact (scalar_exact_board_clint_w8_plus_four_source_store_second_pmp_fault
        timer source cs priv tlb Hbare Hallow Hafter).
Qed.
