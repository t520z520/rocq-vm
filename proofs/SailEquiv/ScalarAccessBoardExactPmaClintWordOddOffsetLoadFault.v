(** * A misaligned word load one or three bytes past a configured CLINT word slot *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  HartStateEquiv PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardExactPmaClintNarrowCheckedRead
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses ScalarAccessPmaRangeComposition
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPmaBareLoadDenial.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_clint_word_odd_offset_addr target (plus_three : bool) : paddr :=
  bv_add_Z (scalar_clint_word_address target) (if plus_three then 3 else 1).

Definition scalar_clint_word_odd_offset_fault_txn target plus_three : BusTxn :=
  (BusLoad (scalar_clint_word_odd_offset_addr target plus_three) W1 RData, BusFault).

Local Lemma scalar_clint_word_odd_offset_device_rejects target plus_three sys s :
  let pa := ST.Physaddr (scalar_clint_word_odd_offset_addr target plus_three) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tmmio tread,
    sail_run handle (Sail.within_mmio_readable pa 1) (s, mem) true (s, mem) tmmio /\
    sail_run handle (Sail.mmio_read (ST.Load ST.Data) pa 1)
      (s, mem) (Values.Err (pa, ST.E_Load_Access_Fault tt)) (s, mem) tread.
Proof.
  intros pa mem Hhart.
  assert (Hwithin : exists trace, sail_run (with_registers reject_effects)
    (Sail.within_clint pa 1) s true s trace).
  { unfold Sail.within_clint. change (negb Sail.plat_have_clint) with false.
    eexists. eapply SailRunNext; [reflexivity|].
    cbn beta zeta. rewrite Hhart.
    unfold pa, scalar_clint_word_odd_offset_addr. destruct plus_three, target as [|compare high];
      try (destruct compare, high); constructor. }
  destruct Hwithin as (twithin & Hwithin).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hwithin) as Hphysical.
  assert (Hread : exists trace, sail_run (with_registers reject_effects)
    (Sail.mmio_read (ST.Load ST.Data) pa 1) s (Values.Err (pa, ST.E_Load_Access_Fault tt)) s trace).
  { eexists. unfold Sail.mmio_read. eapply sail_run_bind; [exact Hwithin|].
    cbn beta iota. unfold Sail.clint_load.
    do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
    unfold pa, scalar_clint_word_odd_offset_addr. destruct plus_three, target as [|compare high];
      try (destruct compare, high); constructor. }
  destruct Hread as (tread & Hread).
  exists (twithin ++ []), tread. split.
  - unfold Sail.within_mmio_readable. cbn [Sail.get_config_rvfi]. unfold ST.Defs.or_boolM at 1.
    eapply sail_run_bind; [exact Hphysical|]. cbn beta iota zeta. constructor.
  - now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.

(** The later byte requests are never reached. Their PMP decisions do not
    occur as premises of this checked execution. *)
Local Lemma scalar_clint_word_odd_offset_checked_first_fault target plus_three sys s priv info tpma tpmp tmmio tread :
  let pa := ST.Physaddr (scalar_clint_word_odd_offset_addr target plus_three) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv pa 4 false)
    (s, mem) (Values.Ok info) (s, mem) tpma ->
  Sail.split_misaligned pa 4 (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (4, 1) ->
  sail_run handle (Sail.pmpCheck pa 1 (ST.Load ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run handle (Sail.within_mmio_readable pa 1) (s, mem) true (s, mem) tmmio ->
  sail_run handle (Sail.mmio_read (ST.Load ST.Data) pa 1)
    (s, mem) (Values.Err (pa, ST.E_Load_Access_Fault tt)) (s, mem) tread ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.Load ST.Data) ST.PBMT_PMA priv pa 4 false false false false)
    (s, mem) (Values.Err (pa, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros pa mem Hpma Hsplit Hpmp Hmmio Hread.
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
  cbn [Sail.bits_of_physaddr]. change (0 * 1) with 0.
  rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
  eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hpmp |].
  cbn beta iota zeta. rewrite mr_seq_return.
  eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hmmio |].
  cbn beta iota zeta.
  eapply ScalarAccessBoardClintCheckedRead.scalar_clint_run_lift_then_catch4;
    [intros T e [regs physical]; reflexivity | exact Hread | constructor].
Qed.

Theorem scalar_exact_board_clint_word_odd_offset_first_fault target plus_three cs priv tlb sys s :
  let pa := scalar_clint_word_odd_offset_addr target plus_three in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W1 AccLoad = true ->
  exists trace,
    sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) 4 false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa W4
      [scalar_clint_word_odd_offset_fault_txn target plus_three] (LoadFault ExcLoadAccessFault pa tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_word_odd_offset_fault_txn target plus_three] sys sys.
Proof.
  intros pa mem eff Hhart Hbare Hregions Hpmp Hlegal Hallow.
  destruct (scalar_clint_word_odd_offset_device_rejects target plus_three sys s Hhart) as (tmmio & tread & Hmmio & Hread).
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s false pa 4
    ltac:(lia) Hregions ltac:(lia)) as (tpma & Hsail_pma).
  assert (Hpma : pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa 4 AccLoad false false = Some pma_mmio_attrs).
  { unfold pa, scalar_clint_word_odd_offset_addr. destruct plus_three, target as [|compare high];
      try (destruct compare, high); reflexivity. }
  assert (Haligned_sail : Sail.is_aligned_paddr (ST.Physaddr pa) 4 = false).
  { unfold pa, scalar_clint_word_odd_offset_addr. destruct plus_three, target as [|compare high];
      try (destruct compare, high); reflexivity. }
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Haligned_sail in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) 4 false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa 1 eff AccLoad Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (tpmp & Hpmp_run).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 1 (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) eff pa W1 AccLoad))
    (s, mem) tpmp) in Hpmp_run.
  rewrite Hallow in Hpmp_run.
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 4 0 ST.CanSplit = ST.returnM (4, 1)).
  { unfold pa, scalar_clint_word_odd_offset_addr. destruct plus_three, target as [|compare high];
      try (destruct compare, high); vm_compute; reflexivity. }
  destruct (scalar_clint_word_odd_offset_checked_first_fault target plus_three sys s (pmp_sail_priv eff)
    _ _ tpmp tmmio tread Hpriority Hsplit Hpmp_run Hmmio Hread) as (trace & Hchecked).
  exists trace. split.
  - now apply sail_mem_read_clint_from_checked_fault.
  - split.
    + assert (Haligned : is_aligned pa W4 = false).
      { unfold pa, scalar_clint_word_odd_offset_addr. destruct plus_three, target as [|compare high];
          try (destruct compare, high); reflexivity. }
      unfold load_scalar_using. rewrite Haligned.
      change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
        (scalar_virtual_ranges (translation_active cs eff) pa W4)
        [scalar_clint_word_odd_offset_fault_txn target plus_three] (LoadFault ExcLoadAccessFault pa tlb)).
      rewrite Hbare.
      assert (Hsource : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(pa, 4%nat)]
        ([] ++ [scalar_clint_word_odd_offset_fault_txn target plus_three])
        (LoadFault ExcLoadAccessFault (scalar_fault_address pa pa pa) tlb)).
      { eapply ScalarReadRangesAccessFault with (pa := pa) (attrs := pma_mmio_attrs).
        - now apply TransDirect_Bare.
        - exact Hpma.
        - now right.
        - assert (Hshape : exists rest,
            scalar_physical_checks cs eff AccLoad pa 4%nat pma_mmio_attrs =
              (pa, W1, pmp_check (csr_pmp cs) eff pa W1 AccLoad) :: rest).
          { unfold pa, scalar_clint_word_odd_offset_addr. destruct plus_three, target as [|compare high];
              try (destruct compare, high); eexists; reflexivity. }
          destruct Hshape as (rest & Hchecks).
          change (scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa 4%nat pma_mmio_attrs)
            [scalar_clint_word_odd_offset_fault_txn target plus_three] (inr pa)).
          rewrite Hchecks, Hallow. apply ScalarReadBusFault. }
      rewrite scalar_bare_load_chunk_fault_address in Hsource. exact Hsource.
    + destruct plus_three, target as [|compare high]; try (destruct compare, high); destruct sys.
      all: econstructor; [eapply Route_CLINT; reflexivity|constructor].
Qed.
