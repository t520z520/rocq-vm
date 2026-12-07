(** * A misaligned LW whose first halfword is rejected by CLINT *)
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
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses ScalarAccessPmaRangeComposition.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_clint_misaligned_word_load_addr : paddr := Z_to_bv 64 0x02000002.
Definition scalar_clint_misaligned_word_load_fault_txn : BusTxn :=
  (BusLoad scalar_clint_misaligned_word_load_addr W2 RData, BusFault).

Local Lemma scalar_clint_misaligned_w2_device_rejects sys s :
  let pa := ST.Physaddr scalar_clint_misaligned_word_load_addr in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tmmio tread,
    sail_run handle (Sail.within_mmio_readable pa 2) (s, mem) true (s, mem) tmmio /\
    sail_run handle (Sail.mmio_read (ST.Load ST.Data) pa 2)
      (s, mem) (Values.Err (pa, ST.E_Load_Access_Fault tt)) (s, mem) tread.
Proof.
  intros pa mem Hhart.
  assert (Hwithin : exists trace, sail_run (with_registers reject_effects)
    (Sail.within_clint pa 2) s true s trace).
  { unfold Sail.within_clint. change (negb Sail.plat_have_clint) with false.
    eexists. eapply SailRunNext; [reflexivity|].
    cbn beta zeta. rewrite Hhart. constructor. }
  destruct Hwithin as (twithin & Hwithin).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hwithin) as Hphysical.
  assert (Hread : exists trace, sail_run (with_registers reject_effects)
    (Sail.mmio_read (ST.Load ST.Data) pa 2) s (Values.Err (pa, ST.E_Load_Access_Fault tt)) s trace).
  { eexists. unfold Sail.mmio_read. eapply sail_run_bind; [exact Hwithin|].
    cbn beta iota. unfold Sail.clint_load.
    do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
    constructor. }
  destruct Hread as (tread & Hread).
  exists (twithin ++ []), tread. split.
  - unfold Sail.within_mmio_readable. cbn [Sail.get_config_rvfi]. unfold ST.Defs.or_boolM at 1.
    eapply sail_run_bind; [exact Hphysical|]. cbn beta iota zeta. constructor.
  - now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.

(** The second planned halfword is never reached. Its PMP decision does not
    occur as a premise of this checked execution. *)
Local Lemma scalar_clint_checked_word_load_first_fault sys s priv info tpma tpmp tmmio tread :
  let pa := ST.Physaddr scalar_clint_misaligned_word_load_addr in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv pa 4 false)
    (s, mem) (Values.Ok info) (s, mem) tpma ->
  Sail.split_misaligned pa 4 (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (2, 2) ->
  sail_run handle (Sail.pmpCheck pa 2 (ST.Load ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run handle (Sail.within_mmio_readable pa 2) (s, mem) true (s, mem) tmmio ->
  sail_run handle (Sail.mmio_read (ST.Load ST.Data) pa 2)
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
  cbn [Sail.bits_of_physaddr]. change (0 * 2) with 0.
  rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
  eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hpmp |].
  cbn beta iota zeta. rewrite mr_seq_return.
  eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hmmio |].
  cbn beta iota zeta.
  eapply ScalarAccessBoardClintCheckedRead.scalar_clint_run_lift_then_catch4;
    [intros T e [regs physical]; reflexivity | exact Hread | constructor].
Qed.

Theorem scalar_exact_board_clint_misaligned_word_load_first_fault cs priv tlb sys s :
  let pa := scalar_clint_misaligned_word_load_addr in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W2 AccLoad = true ->
  exists trace,
    sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) 4 false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa W4
      [scalar_clint_misaligned_word_load_fault_txn] (LoadFault ExcLoadAccessFault pa tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_misaligned_word_load_fault_txn] sys sys.
Proof.
  intros pa mem eff Hhart Hbare Hregions Hpmp Hlegal Hallow.
  destruct (scalar_clint_misaligned_w2_device_rejects sys s Hhart) as (tmmio & tread & Hmmio & Hread).
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s false pa 4
    ltac:(lia) Hregions ltac:(lia)) as (tpma & Hsail_pma).
  change (sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr pa) 4 (ST.Load ST.Data) ST.PBMT_PMA false)
    s (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0)) s tpma) in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) 4 false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa 2 eff AccLoad Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (tpmp & Hpmp_run).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 2 (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) eff pa W2 AccLoad))
    (s, mem) tpmp) in Hpmp_run.
  rewrite Hallow in Hpmp_run.
  destruct (scalar_clint_checked_word_load_first_fault sys s (pmp_sail_priv eff) _ _ tpmp tmmio tread
    Hpriority ltac:(vm_compute; reflexivity) Hpmp_run Hmmio Hread) as (trace & Hchecked).
  exists trace. split.
  - now apply sail_mem_read_clint_from_checked_fault.
  - split.
    + change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
        (scalar_virtual_ranges (translation_active cs eff) pa W4)
        [scalar_clint_misaligned_word_load_fault_txn] (LoadFault ExcLoadAccessFault pa tlb)).
      rewrite Hbare.
      change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(pa, 4%nat)]
        ([] ++ [scalar_clint_misaligned_word_load_fault_txn])
        (LoadFault ExcLoadAccessFault (scalar_fault_address pa pa pa) tlb)).
      eapply ScalarReadRangesAccessFault with (pa := pa) (attrs := pma_mmio_attrs).
      * now apply TransDirect_Bare.
      * reflexivity.
      * now right.
      * change (scalar_read_chunks []
          ((pa, W2, pmp_check (csr_pmp cs) eff pa W2 AccLoad) ::
           [(bv_add_Z pa 2, W2, pmp_check (csr_pmp cs) eff (bv_add_Z pa 2) W2 AccLoad)])
          [scalar_clint_misaligned_word_load_fault_txn] (inr pa)).
        rewrite Hallow. apply ScalarReadBusFault.
    + destruct sys. econstructor; [eapply Route_CLINT; reflexivity|constructor].
Qed.
