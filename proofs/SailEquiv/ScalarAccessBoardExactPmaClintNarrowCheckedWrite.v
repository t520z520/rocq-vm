(** * Checked aligned byte and halfword CLINT write fault propagation *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailEarlyReturn Sv39EquivWalkRun ScalarAccessBoardClintCheckedRead
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPmaClintNarrowStoreFault
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessPmaRangeComposition PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan MemComposition
  PCBridge ScalarAccessBoardExactPmaBareLoadDenial ScalarAccessFaultAddress
  ScalarAccessPaging ScalarAccessBareTranslation ScalarAccessVirtualRead ScalarAccessSourceGeometry
  ScalarAccessOrdinaryTrapHandler ScalarAccessTrapHandler ClockBridge HartStateEquiv
  ScalarAccessExecuteStore ScalarAccessMmioStoreWidth ScalarAccessWriteLoop MemMisalignedMacro.
From RocqVM.Base Require Import Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_checked_mem_write_mmio_single_fault {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (pa : paddr) (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (state : S) (info : ST.Phys_Mem_Access_Info) (w : AccessWidth)
    (data : mword (8 * width_bytes_Z w))
    fault tpma tpmp tmmio twrite :
  let bytes := width_bytes_Z w in
  Sail.is_aligned_paddr (ST.Physaddr pa) bytes = true ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) pbmt priv
      (ST.Physaddr pa) bytes false) state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) bytes
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, bytes) ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) bytes (ST.Store ST.Data) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) bytes)
    state true state tmmio ->
  sail_run handle (Sail.mmio_write (ST.Physaddr pa) bytes data)
    state (Values.Err fault) state twrite ->
  exists trace, sail_run handle
    (Sail.checked_mem_write (ST.Physaddr pa) bytes data (ST.Store ST.Data)
      pbmt priv tt false false false)
    state (Values.Err fault) state trace.
Proof.
  intros bytes Haligned Hpma Hsplit Hpmp Hmmio Hwrite.
  assert (Hslice : @ScalarAccessWriteLoop.scalar_write_chunk bytes bytes data 0 = data).
  { unfold ScalarAccessWriteLoop.scalar_write_chunk, bytes.
    destruct w;
      [exact (MemComposition.sail_subrange_full_width W1 data)
      |exact (MemComposition.sail_subrange_full_width W2 data)
      |exact (MemComposition.sail_subrange_full_width W4 data)
      |exact (MemComposition.sail_subrange_full_width W8 data)]. }
  unfold ScalarAccessWriteLoop.scalar_write_chunk in Hslice.
  exists (tpma ++ tpmp ++ tmmio ++ twrite).
  unfold Sail.checked_mem_write.
  eapply run_lift_then_catch; [exact no_extra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing].
  cbn [Sail.write_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  unfold ST.Defs.untilMT.
  cbn [ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr]. change (0 * bytes) with 0.
  rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
  eapply run_lift_then_catch3; [exact no_extra | exact Hpmp |].
  cbn beta iota zeta. rewrite mr_seq_return.
  eapply run_lift_then_catch3; [exact no_extra | exact Hmmio |].
  cbn beta iota zeta. rewrite Hslice.
  rewrite <- (app_nil_r twrite).
  eapply ScalarAccessMmioStoreWidth.scalar_mmio_run_lift_then_catch4;
    [exact no_extra | exact Hwrite |].
  cbn beta iota zeta.
  cbn [ST.Defs.bind0 ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind].
  constructor.
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma scalar_clint_narrow_within_mmio_writable target w s mem :
  w = W1 \/ w = W2 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists trace, sail_run handle
    (Sail.within_mmio_writable (ST.Physaddr (scalar_clint_word_address target)) (width_bytes_Z w))
    (s, mem) true (s, mem) trace.
Proof.
  intros Hnarrow Hhart.
  assert (Hwithin : exists trace, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr (scalar_clint_word_address target)) (width_bytes_Z w))
    s true s trace).
  { unfold Sail.within_clint.
    change (negb Sail.plat_have_clint) with false.
    eexists. eapply SailRunNext; [reflexivity|].
    cbn beta zeta. rewrite Hhart.
    destruct Hnarrow as [-> | ->]; destruct target as [|compare high];
      try (destruct compare, high); constructor. }
  destruct Hwithin as (trace & Hwithin).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hwithin) as Hphysical.
  exists (trace ++ []). unfold Sail.within_mmio_writable. cbn [Sail.get_config_rvfi].
  unfold ST.Defs.or_boolM at 1. eapply sail_run_bind; [exact Hphysical|].
  cbn beta iota zeta. constructor.
Qed.

Theorem scalar_exact_board_clint_narrow_checked_store_fault target w (source : word64) cs priv tlb sys s :
  let pa := scalar_clint_word_address target in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z w in
  w = W1 \/ w = W2 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  exists ea_trace write_trace,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) width (pmp_sail_priv eff)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) ea_trace /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) width (scalar_store_payload w source)
      (pmp_sail_priv eff) (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) write_trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w source)
      [scalar_clint_narrow_store_fault_txn target w source] (StoreFault ExcStoreAccessFault pa [] tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_narrow_store_fault_txn target w source] sys sys.
Proof.
  intros pa mem eff width Hnarrow Hhart Hbare Hregions Hpmp Hlegal Hallow.
  destruct (scalar_exact_board_clint_narrow_store_fault_body target w source cs priv tlb sys s
      Hnarrow Hhart Hbare Hallow) as (twrite & Hwrite & Hsource & Hbus).
  destruct (scalar_clint_narrow_within_mmio_writable target w s mem Hnarrow Hhart) as (tmmio & Hmmio).
  assert (Hsize : 0 < width <= 8).
  { unfold width. destruct Hnarrow as [-> | ->].
    - change (0 < 1 <= 8). lia.
    - change (0 < 2 <= 8). lia. }
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) width = true).
  { unfold pa, width. destruct Hnarrow as [-> | ->]; destruct target as [|compare high];
      try (destruct compare, high); reflexivity. }
  assert (Hrem : Z.rem (bv_unsigned pa) width = 0).
  { unfold pa, width. destruct Hnarrow as [-> | ->]; destruct target as [|compare high];
      try (destruct compare, high); reflexivity. }
  assert (Hpma : pma_check_range cfg pa width AccStore false false = Some pma_mmio_attrs).
  { unfold pa, width. destruct Hnarrow as [-> | ->]; destruct target as [|compare high];
      try (destruct compare, high); reflexivity. }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa width
    ltac:(lia) Hregions Hsize) as (tpma & Hsail_pma).
  change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa width AccStore false false = Some pma_mmio_attrs) in Hpma.
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Halign in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) width false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa width eff AccStore Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (tpmp & Hpmp_run).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff pa w AccStore))
    (s, mem) tpmp) in Hpmp_run.
  rewrite Hallow in Hpmp_run.
  pose proof (sail_split_misaligned_aligned pa w 0 ST.CannotSplit Hrem) as Hsplit.
  assert (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs physical]. reflexivity. }
  destruct (sail_mem_write_ea_mmio_single handle Hnoextra pa (pmp_sail_priv eff) ST.PBMT_PMA
    (s, mem) (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0) w _ tpmp tmmio
    Halign Hpriority Hsplit Hpmp_run Hmmio) as (tea & Hea).
  destruct (sail_checked_mem_write_mmio_single_fault handle Hnoextra pa (pmp_sail_priv eff) ST.PBMT_PMA
    (s, mem) (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0) w (scalar_store_payload w source)
    (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt) _ tpmp tmmio twrite
    Halign Hpriority Hsplit Hpmp_run Hmmio Hwrite) as (tchecked & Hchecked).
  exists tea, (tchecked ++ []). split; [exact Hea|]. split.
  - unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
    eapply sail_run_bind; [exact Hchecked |]. cbn beta iota zeta. constructor.
  - exact (conj Hsource Hbus).
Qed.
