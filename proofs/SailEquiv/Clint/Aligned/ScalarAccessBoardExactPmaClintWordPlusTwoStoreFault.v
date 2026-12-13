(** * Checked Sail word store faults two bytes past a configured CLINT word slot *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  HartStateEquiv PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses ScalarAccessPmaRangeComposition
  ScalarAccessBoardExactPmaClintWordPlusTwoLoadFault ScalarAccessBoardExactPmaClintWordPlusTwoStoreSource
  ScalarAccessExecuteStore ScalarAccessGeometry ScalarAccessMmioStoreWidth ScalarAccessWriteLoop MemMisalignedMacro.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma scalar_clint_word_plus_two_writable target (high : bool) s mem :
  let pa := bv_add_Z (scalar_clint_word_plus_two_addr target) (if high then 2 else 0) in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists trace, sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 2)
    (s, mem) true (s, mem) trace.
Proof.
  intros pa Hhart.
  assert (Hwithin : exists trace, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr pa) 2) s true s trace).
  { unfold Sail.within_clint. change (negb Sail.plat_have_clint) with false.
    eexists. eapply SailRunNext; [reflexivity|]. cbn beta zeta. rewrite Hhart.
    unfold pa, scalar_clint_word_plus_two_addr. destruct high, target as [|compare upper];
      try (destruct compare, upper); constructor. }
  destruct Hwithin as (trace & Hwithin).
  exists (trace ++ []). unfold Sail.within_mmio_writable. cbn [Sail.get_config_rvfi].
  unfold ST.Defs.or_boolM at 1.
  eapply sail_run_bind; [eapply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical; exact Hwithin|].
  cbn beta iota zeta. constructor.
Qed.

Local Lemma scalar_clint_word_plus_two_reject_write target s mem (data : mword 16) :
  let pa := ST.Physaddr (scalar_clint_word_plus_two_addr target) in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists trace, sail_run handle (Sail.mmio_write pa 2 data)
    (s, mem) (Values.Err (pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace.
Proof.
  intros pa Hhart.
  assert (Hwithin : exists trace, sail_run (with_registers reject_effects)
    (Sail.within_clint pa 2) s true s trace).
  { unfold Sail.within_clint. change (negb Sail.plat_have_clint) with false.
    eexists. eapply SailRunNext; [reflexivity|]. cbn beta zeta. rewrite Hhart.
    unfold pa, scalar_clint_word_plus_two_addr. destruct target as [|compare high];
      try (destruct compare, high); constructor. }
  destruct Hwithin as (twithin & Hwithin).
  assert (Hwrite : exists trace, sail_run (with_registers reject_effects)
    (Sail.mmio_write pa 2 data) s (Values.Err (pa, ST.E_SAMO_Access_Fault tt)) s trace).
  { eexists. unfold Sail.mmio_write. eapply sail_run_bind; [exact Hwithin|].
    cbn beta iota. unfold Sail.clint_store.
    do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
    unfold pa, scalar_clint_word_plus_two_addr. destruct target as [|compare high];
      try (destruct compare, high); constructor. }
  destruct Hwrite as (trace & Hwrite). exists trace.
  now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.

(** The address announcement checks both chunks. The value phase stops at the
    first unsupported halfword. *)
Theorem scalar_exact_board_clint_word_plus_two_checked_store_fault target (source : word64) cs priv tlb sys s :
  let pa := scalar_clint_word_plus_two_addr target in
  let hi := bv_add_Z pa 2 in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W2 AccStore = true ->
  pmp_check (csr_pmp cs) eff hi W2 AccStore = true ->
  exists tea twrite,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 4 ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) 4 (scalar_store_payload W4 source) ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) twrite /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W4 (word_to_le_bytes W4 source)
      [scalar_clint_word_plus_two_store_fault_txn target source] (StoreFault ExcStoreAccessFault pa [] tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_word_plus_two_store_fault_txn target source] sys sys.
Proof.
  intros pa hi mem eff ps Hhart Hbare Hregions Hpmp Hlegal Hlow Hhigh.
  pose proof (scalar_exact_board_clint_word_plus_two_source_store_fault target source cs priv tlb sys
    Hbare Hlow Hhigh) as Hsource.
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa 4
    ltac:(lia) Hregions ltac:(lia)) as (tpma & Hsail_pma).
  pose proof (scalar_clint_word_plus_two_store_pma target) as Hpma.
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) 4 = false).
  { unfold pa, scalar_clint_word_plus_two_addr. destruct target as [|compare high];
      try (destruct compare, high); reflexivity. }
  change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa 4 AccStore false false =
    Some pma_mmio_attrs) in Hpma.
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Halign in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA ps (ST.Physaddr pa) 4 false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 4 0 ST.CanSplit = ST.returnM (2, 2)).
  { unfold pa, scalar_clint_word_plus_two_addr. destruct target as [|compare high];
      try (destruct compare, high); vm_compute; reflexivity. }
  change (Sail.split_misaligned (ST.Physaddr pa) 4
    (ST.Phys_Mem_Access_Info_granule_size_exp (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0))
    (ST.Phys_Mem_Access_Info_splittable (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0)) =
    ST.returnM (2, 2)) in Hsplit.
  assert (Hperm : forall addr, pmp_check (csr_pmp cs) eff addr W2 AccStore = true ->
    exists trace, sail_run handle (Sail.pmpCheck (ST.Physaddr addr) 2 (ST.Store ST.Data) ps)
      (s, mem) None (s, mem) trace).
  { intros addr Hallow.
    destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
      addr 2 eff AccStore Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (trace & Hrun).
    change (sail_run handle (Sail.pmpCheck (ST.Physaddr addr) 2 (ST.Store ST.Data) ps)
      (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff addr W2 AccStore))
      (s, mem) trace) in Hrun.
    rewrite Hallow in Hrun. now exists trace. }
  destruct (Hperm pa Hlow) as (tpl & Hpl).
  destruct (Hperm hi Hhigh) as (tph & Hph).
  destruct (scalar_clint_word_plus_two_writable target false s mem Hhart) as (tml & Hml).
  cbv beta iota zeta in Hml.
  replace (bv_add_Z (scalar_clint_word_plus_two_addr target) 0) with pa in Hml.
  2: { unfold pa. destruct target as [|compare high]; try (destruct compare, high); reflexivity. }
  change (sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 2)
    (s, mem) true (s, mem) tml) in Hml.
  destruct (scalar_clint_word_plus_two_writable target true s mem Hhart) as (tmh & Hmh).
  change (sail_run handle (Sail.within_mmio_writable (ST.Physaddr hi) 2)
    (s, mem) true (s, mem) tmh) in Hmh.
  assert (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs physical]. reflexivity. }
  assert (Hannounce : exists trace,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 4 ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) trace).
  { eexists. unfold Sail.mem_write_ea.
    eapply run_lift_then_catch; [exact Hnoextra | exact Hpriority |].
    cbn beta iota zeta. rewrite mr_bind_return.
    rewrite Hsplit, mr_lift_return, mr_bind_return.
    cbn beta iota zeta.
    cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.write_kind_of_flags].
    rewrite mr_lift_return, mr_bind_return. cbn beta iota zeta.
    unfold ST.Defs.untilMT. cbn [ST.Defs.untilMT' ST.Defs.Zwf_guarded].
    rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
    cbn [Sail.bits_of_physaddr]. change (0 * 2) with 0.
    rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
    eapply run_lift_then_catch3; [exact Hnoextra | exact Hpl |].
    cbn beta iota zeta. unfold ST.Defs.bind0.
    eapply MemMisalignedMacro.run_lift_then_catch4; [exact Hnoextra | exact Hml |].
    cbn beta iota zeta. cbn [negb]. repeat rewrite mr_bind_return.
    try change (if 0 =? 2 - 1 then (true, 0) else (false, 0 + 1)) with (false, 1).
    cbn [ST.Defs.bind ST.Defs.returnR ST.Defs.returnm ST.Interface.iMon_bind].
    cbn [ST.Defs.untilMT' ST.Defs.Zwf_guarded].
    cbn beta iota zeta.
    try rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
    change (1 * 2) with 2. try rewrite !sail_scalar_address_offset.
    eapply run_lift_then_catch3; [exact Hnoextra | exact Hph |].
    cbn beta iota zeta. unfold ST.Defs.bind0.
    eapply MemMisalignedMacro.run_lift_then_catch4; [exact Hnoextra | exact Hmh |].
    cbn beta iota zeta. cbn [negb]. repeat rewrite mr_bind_return.
    try change (if 1 =? 2 - 1 then (true, 1) else (false, 1 + 1)) with (true, 1).
    cbn [ST.Defs.bind ST.Defs.returnR ST.Defs.returnm ST.Interface.iMon_bind].
    constructor. }
  destruct Hannounce as (tea & Hea).
  destruct (scalar_clint_word_plus_two_reject_write target s mem
    (@scalar_write_chunk 4 2 (scalar_store_payload W4 source) 0) Hhart) as (td & Hd).
  assert (Hvalue : exists trace, sail_run handle
    (Sail.checked_mem_write (ST.Physaddr pa) 4 (scalar_store_payload W4 source)
      (ST.Store ST.Data) ST.PBMT_PMA ps tt false false false)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace).
  { eexists. unfold Sail.checked_mem_write.
    eapply run_lift_then_catch; [exact Hnoextra | exact Hpriority |].
    cbn beta iota zeta. rewrite mr_bind_return.
    rewrite Hsplit, mr_lift_return, mr_bind_return.
    cbn beta iota zeta.
    cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.write_kind_of_flags].
    rewrite mr_lift_return, mr_bind_return. cbn beta iota zeta.
    unfold ST.Defs.untilMT. cbn [ST.Defs.untilMT' ST.Defs.Zwf_guarded].
    rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
    cbn [Sail.bits_of_physaddr]. change (0 * 2) with 0.
    rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
    eapply run_lift_then_catch3; [exact Hnoextra | exact Hpl |].
    cbn beta iota zeta. rewrite mr_seq_return.
    eapply run_lift_then_catch3; [exact Hnoextra | exact Hml |].
    cbn beta iota zeta.
    eapply ScalarAccessMmioStoreWidth.scalar_mmio_run_lift_then_catch4; [exact Hnoextra | exact Hd |].
    cbn beta iota zeta.
    cbn [ST.Defs.bind0 ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind].
    constructor.
  }
  destruct Hvalue as (twrite & Hwrite).
  exists tea, (twrite ++ []). split; [exact Hea|]. split; [|exact Hsource].
  unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
  eapply sail_run_bind; [exact Hwrite |]. cbn beta iota zeta. constructor.
Qed.
