(** * Generated split CLINT load denied by PMP on its second word *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  HartStateEquiv PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan ClintEquiv_Profile
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardExactPmaClintNarrowCheckedRead
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses ScalarAccessPmaRangeComposition
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPmaClintW8PlusFourLoadSource
  ScalarAccessGeometry MemMisalignedMacro
  ScalarAccessBoardExactPmaClintW8SecondPmpSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma scalar_clint_w8_plus_four_checked_load_second_pmp_fault pa sys s priv info value
    tpma tpmp tmmio tread tpmp1 :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let addr := ST.Physaddr pa in
  let next := ST.Physaddr (bv_add_Z pa 4) in
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv addr 8 false)
    (s, mem) (Values.Ok info) (s, mem) tpma ->
  Sail.split_misaligned addr 8 (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (2, 4) ->
  sail_run handle (Sail.pmpCheck addr 4 (ST.Load ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run handle (Sail.within_mmio_readable addr 4) (s, mem) true (s, mem) tmmio ->
  sail_run handle (Sail.mmio_read (ST.Load ST.Data) addr 4) (s, mem) (Values.Ok value) (s, mem) tread ->
  sail_run handle (Sail.pmpCheck next 4 (ST.Load ST.Data) priv)
    (s, mem) (Some (ST.E_Load_Access_Fault tt)) (s, mem) tpmp1 ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.Load ST.Data) ST.PBMT_PMA priv addr 8 false false false false)
    (s, mem) (Values.Err (next, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros mem addr next Hpma Hsplit Hpmp Hmmio Hread Hpmp1.
  eexists. unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [intros T e [regs physical]; reflexivity | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_assert_true, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr]. change (0 * 4) with 0.
  rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
  eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hpmp |].
  cbn beta iota zeta. rewrite mr_seq_return.
  eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hmmio |].
  cbn beta iota zeta.
  eapply ScalarAccessBoardClintCheckedRead.scalar_clint_run_lift_then_catch4;
    [intros T e [regs physical]; reflexivity | exact Hread |].
  cbn beta iota zeta. rewrite mr_bind_return.
  change (if 0 =? 2 - 1 then (true, 0) else (false, 0 + 1)) with (false, 1).
  cbn beta iota zeta. rewrite mr_bind_return.
  cbn beta iota zeta. rewrite MemMisalignedMacro.untilMT'_unfold.
  cbn beta iota zeta.
  destruct (Z_ge_dec (2 - 1) 0) as [Hge|Hlt]; [|exfalso; lia].
  cbn beta iota zeta.
  try rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_assert_true, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr]. change (1 * 4) with 4.
  rewrite ScalarAccessGeometry.sail_scalar_address_offset.
  eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hpmp1 |].
  cbn beta iota zeta. unfold ST.Defs.bind0.
  cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind].
  constructor.
Qed.

Theorem scalar_exact_board_clint_w8_plus_four_load_second_pmp_fault timer cs priv tlb sys s :
  let pa := scalar_clint_w8_plus_four_load_addr (Some timer) in
  let fault := bv_add_Z pa 4 in
  let txns := [scalar_clint_word_load_txn (scalar_clint_w8_timer_high_word timer) (sys_clint sys)] in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccLoad = false ->
  exists trace,
    sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) 8 false false false)
      (s, mem) (Values.Err (ST.Physaddr fault, ST.E_Load_Access_Fault tt)) (s, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8
      txns (LoadFault ExcLoadAccessFault fault tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) txns sys sys.
Proof.
  intros pa fault txns mem eff Hhart Hclint Hbare Hregions Hpmp Hlegal Hallow Hafter.
  pose proof (scalar_exact_board_clint_w8_plus_four_source_load_second_pmp_fault timer cs priv tlb sys
    Hbare Hallow Hafter) as Hsource.
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s false pa 8
    ltac:(lia) Hregions ltac:(lia)) as (tpma & Hsail_pma).
  assert (Hpma : pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa 8 AccLoad false false = Some pma_mmio_attrs).
  { unfold pa. destruct timer; reflexivity. }
  assert (Haligned_sail : Sail.is_aligned_paddr (ST.Physaddr pa) 8 = false).
  { unfold pa. destruct timer; reflexivity. }
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Haligned_sail in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) 8 false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  assert (Hperm : forall addr, exists trace, sail_run handle
    (Sail.pmpCheck (ST.Physaddr addr) 4 (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) eff addr W4 AccLoad))
    (s, mem) trace).
  { intro addr.
    exact (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
      addr 4 eff AccLoad Hpmp Hlegal ltac:(unfold bv_modulus; lia)). }
  destruct (Hperm pa) as (tpmp & Hpmp0). rewrite Hallow in Hpmp0.
  destruct (Hperm fault) as (tpmp1 & Hpmp1). unfold fault in Hpmp1. rewrite Hafter in Hpmp1.
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 8 0 ST.CanSplit = ST.returnM (2, 4)).
  { unfold pa. destruct timer; vm_compute; reflexivity. }
  destruct (scalar_sail_board_clint_word_within_mmio_readable board s mem
    (scalar_clint_w8_timer_high_word timer) Hhart) as (tmmio0 & Hmmio0).
  destruct (scalar_sail_board_clint_word_read 0x80000000 sys s
    (scalar_clint_w8_timer_high_word timer) Hhart Hclint) as (tread0 & Hread0 & _).
  cbv beta iota zeta in Hread0.
  rewrite scalar_clint_w8_timer_high_word_addr in Hmmio0, Hread0.
  destruct (scalar_clint_w8_plus_four_checked_load_second_pmp_fault pa sys s (pmp_sail_priv eff)
    _ _ _ _ _ _ _ Hpriority Hsplit Hpmp0 Hmmio0 Hread0 Hpmp1) as (trace & Hchecked).
  exists trace. split.
  - now apply sail_mem_read_clint_from_checked_fault.
  - exact Hsource.
Qed.
