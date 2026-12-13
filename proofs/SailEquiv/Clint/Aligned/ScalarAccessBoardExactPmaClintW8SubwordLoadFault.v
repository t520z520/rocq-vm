(** * A misaligned CLINT doubleword load whose first byte or halfword is rejected *)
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
  ScalarAccessBoardExactPmaClintWordMisalignedLoadData ScalarAccessBoardExactPmaClintW8SubwordLoadSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Definition scalar_clint_w8_subword_layout offset : (Z * Z)%type :=
  match offset with
  | ScalarClintWordPlusTwo => (4, 2)
  | ScalarClintWordOddOffset _ => (8, 1)
  end.

Local Ltac destruct_route target upper offset :=
  destruct upper; destruct offset as [|plus_three]; try destruct plus_three;
  destruct target as [timer|]; try destruct timer.

Local Lemma scalar_clint_w8_subword_load_device_rejects target upper offset sys s :
  let pa := ST.Physaddr (scalar_clint_w8_subword_load_addr target upper offset) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let chunk := width_bytes_Z (scalar_clint_word_misaligned_chunk_width offset) in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tmmio tread,
    sail_run handle (Sail.within_mmio_readable pa chunk) (s, mem) true (s, mem) tmmio /\
    sail_run handle (Sail.mmio_read (ST.Load ST.Data) pa chunk)
      (s, mem) (Values.Err (pa, ST.E_Load_Access_Fault tt)) (s, mem) tread.
Proof.
  intros pa mem chunk Hhart.
  assert (Hwithin : exists trace, sail_run (with_registers reject_effects)
    (Sail.within_clint pa chunk) s true s trace).
  { unfold Sail.within_clint. change (negb Sail.plat_have_clint) with false.
    eexists. eapply SailRunNext; [reflexivity|].
    cbn beta zeta. rewrite Hhart.
    unfold pa, chunk, scalar_clint_w8_subword_load_addr.
    destruct_route target upper offset; constructor. }
  destruct Hwithin as (twithin & Hwithin).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hwithin) as Hphysical.
  assert (Hread : exists trace, sail_run (with_registers reject_effects)
    (Sail.mmio_read (ST.Load ST.Data) pa chunk) s (Values.Err (pa, ST.E_Load_Access_Fault tt)) s trace).
  { eexists. unfold Sail.mmio_read. eapply sail_run_bind; [exact Hwithin|].
    cbn beta iota. unfold Sail.clint_load.
    do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
    unfold pa, chunk, scalar_clint_w8_subword_load_addr.
    destruct_route target upper offset; constructor. }
  destruct Hread as (tread & Hread).
  exists (twithin ++ []), tread. split.
  - unfold Sail.within_mmio_readable. cbn [Sail.get_config_rvfi]. unfold ST.Defs.or_boolM at 1.
    eapply sail_run_bind; [exact Hphysical|]. cbn beta iota zeta. constructor.
  - now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.

(** The rejected first chunk stops the loop before any later PMP check. *)
Local Lemma scalar_clint_w8_subword_checked_load_fault target upper offset sys s priv info tpma tpmp tmmio tread :
  let pa := ST.Physaddr (scalar_clint_w8_subword_load_addr target upper offset) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let chunk := width_bytes_Z (scalar_clint_word_misaligned_chunk_width offset) in
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv pa 8 false)
    (s, mem) (Values.Ok info) (s, mem) tpma ->
  Sail.split_misaligned pa 8 (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (scalar_clint_w8_subword_layout offset) ->
  sail_run handle (Sail.pmpCheck pa chunk (ST.Load ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run handle (Sail.within_mmio_readable pa chunk) (s, mem) true (s, mem) tmmio ->
  sail_run handle (Sail.mmio_read (ST.Load ST.Data) pa chunk)
    (s, mem) (Values.Err (pa, ST.E_Load_Access_Fault tt)) (s, mem) tread ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.Load ST.Data) ST.PBMT_PMA priv pa 8 false false false false)
    (s, mem) (Values.Err (pa, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros pa mem chunk Hpma Hsplit Hpmp Hmmio Hread.
  destruct offset; cbn [scalar_clint_w8_subword_layout] in Hsplit.
  all: eexists; unfold Sail.checked_mem_read.
  all: eapply run_lift_then_catch; [intros T e [regs physical]; reflexivity | exact Hpma |].
  all: cbn beta iota zeta; rewrite mr_bind_return.
  all: rewrite Hsplit, mr_lift_return, mr_bind_return.
  all: cbn beta iota zeta.
  all: cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags].
  all: rewrite mr_lift_return, mr_bind_return.
  all: cbn beta iota zeta.
  all: cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  all: rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_assert_true, mr_lift_return, mr_bind_return.
  all: cbn [Sail.bits_of_physaddr].
  all: first [change (0 * 1) with 0 | change (0 * 2) with 0].
  all: rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
  all: eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hpmp |].
  all: cbn beta iota zeta; rewrite mr_seq_return.
  all: eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hmmio |].
  all: cbn beta iota zeta.
  all: eapply ScalarAccessBoardClintCheckedRead.scalar_clint_run_lift_then_catch4;
    [intros T e [regs physical]; reflexivity | exact Hread | constructor].
Qed.

Theorem scalar_exact_board_clint_w8_subword_first_fault target upper offset cs priv tlb sys s :
  let pa := scalar_clint_w8_subword_load_addr target upper offset in
  let txn := scalar_clint_w8_subword_load_fault_txn target upper offset in
  let w := scalar_clint_word_misaligned_chunk_width offset in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  exists trace,
    sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) 8 false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8
      [txn] (LoadFault ExcLoadAccessFault pa tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys.
Proof.
  intros pa txn w mem eff Hhart Hbare Hregions Hpmp Hlegal Hallow.
  destruct (scalar_clint_w8_subword_load_device_rejects target upper offset sys s Hhart)
    as (tmmio & tread & Hmmio & Hread).
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s false pa 8
    ltac:(lia) Hregions ltac:(lia)) as (tpma & Hsail_pma).
  pose proof (scalar_clint_w8_subword_load_pma target upper offset) as Hpma.
  change (pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa 8 AccLoad false false = Some pma_mmio_attrs) in Hpma.
  assert (Haligned_sail : Sail.is_aligned_paddr (ST.Physaddr pa) 8 = false).
  { unfold pa. destruct_route target upper offset; reflexivity. }
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Haligned_sail in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) 8 false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  assert (Hbounded : 0 <= width_bytes_Z w < bv_modulus 64).
  { unfold w, bv_modulus. destruct offset; cbv [scalar_clint_word_misaligned_chunk_width width_bytes_Z width_bytes]; lia. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa (width_bytes_Z w) eff AccLoad Hpmp Hlegal Hbounded) as (tpmp & Hpmp_run).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z w)
    (ST.Load ST.Data) (pmp_sail_priv eff)) (s, mem)
    (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) eff pa w AccLoad))
    (s, mem) tpmp) in Hpmp_run.
  rewrite Hallow in Hpmp_run.
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 8 0 ST.CanSplit =
    ST.returnM (scalar_clint_w8_subword_layout offset)).
  { unfold pa. destruct_route target upper offset; vm_compute; reflexivity. }
  destruct (scalar_clint_w8_subword_checked_load_fault target upper offset sys s (pmp_sail_priv eff)
    _ _ tpmp tmmio tread Hpriority Hsplit Hpmp_run Hmmio Hread) as (trace & Hchecked).
  exists trace. split.
  - now apply sail_mem_read_clint_from_checked_fault.
  - exact (scalar_exact_board_clint_w8_subword_source_load_fault target upper offset cs priv tlb sys Hbare Hallow).
Qed.
