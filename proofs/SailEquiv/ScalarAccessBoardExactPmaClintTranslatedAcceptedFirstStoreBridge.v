(** * Pair a successful first CLINT store with an independently paired next page *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan
  ClintEquiv_Profile ScalarAccessExecuteStore ScalarAccessVirtualWrite
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardExactPmaBareDeviceStoreWidth
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstWord ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStore
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStorePhysical
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreVirtual.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Local Definition scalar_clint_accepted_low_written sys payload :=
  BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
    (clint_write_reg 1 (sys_clint sys) 0xBFFC W4 payload)
    (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys).

Local Lemma scalar_clint_accepted_low_route_state pa sys sys' payload :
  bv_unsigned pa = 0x0200BFFC ->
  bus (BusStore pa W4 payload) sys (BusOk (Z_to_bv 64 0)) sys' ->
  sys' = scalar_clint_accepted_low_written sys payload.
Proof.
  intros Hpa Hroute.
  assert (Heq : pa = Z_to_bv 64 0x0200BFFC) by (apply bv_eq; exact Hpa).
  subst pa. unfold bus in Hroute.
  inversion Hroute as [| req state resp clint' Hrange Hclint | | | | | |]; subst;
    try discriminate;
    try solve [match goal with
      | H : req_in_range _ _ _ = true |- _ => change (false = true) in H; discriminate
      | H : req_in_sail_sig_range _ _ = true |- _ => change (false = true) in H; discriminate
      end].
  change ((BusOk (Z_to_bv 64 0), clint_write_reg 1 (sys_clint sys) 0xBFFC W4 payload) =
    (BusOk (Z_to_bv 64 0), clint')) in Hclint.
  injection Hclint as Hstate. now rewrite <- Hstate.
Qed.

Theorem scalar_exact_board_clint_translated_accepted_first_store_pair
    va pa (source : word64) cs priv tlb tlb' walk sys sys_walk pre translated tpage ttrans
    after later source_result sail_after sail_result tlater :
  let eff := effective_priv cs priv AccStore in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let before := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys_walk) (sys_ram sys_walk) in
  let next := @add_vec_int 64 va 4 in
  let bytes := word_to_le_bytes W8 source in
  let low := le_bytes_to_word64 (firstn 4 (firstn 4 bytes)) in
  let txn := (BusStore pa W4 low, BusOk (Z_to_bv 64 0)) in
  let high := scalar_virtual_store_piece 8 (scalar_store_payload W8 source) 4 4 in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); (next, 4%nat)] ->
  @Sail.split_on_page_boundary 64 va 8 = ST.returnM (4, 4) ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys_walk ->
  scalar_uniform_width pa 4 = W4 ->
  scalar_clint_window pa 4 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  R_clint_hart_zero (sys_clint sys_walk) translated ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, before) true (pre, before) tpage ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, before) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  (forall written tea twrite,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 4 (pmp_sail_priv eff)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (translated, mem) (Values.Ok tt) (translated, mem) tea ->
    sail_run handle
      (Sail.checked_mem_write (ST.Physaddr pa) 4
        (scalar_virtual_store_piece 8 (scalar_store_payload W8 source) 0 4)
        (ST.Store ST.Data) ST.PBMT_PMA (pmp_sail_priv eff) tt false false false)
      (translated, mem) (Values.Ok true) (written, mem) twrite ->
    R_clint_hart_zero (sys_clint (scalar_clint_accepted_low_written sys_walk low)) written ->
    scalar_write_ranges translate_addr_direct cfg cs priv [] tlb' [(next, 4%nat)]
      (skipn 4 bytes) later source_result /\
    bus_txns_step bus later (scalar_clint_accepted_low_written sys_walk low) after /\
    sail_run handle
      (Sail.translate_and_write_value (ST.Virtaddr next) 4 high (ST.Store ST.Data) ai false false false)
      (written, mem) sail_result sail_after tlater) ->
  exists trace,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 bytes
      (walk ++ txn :: later) source_result /\
    bus_txns_step bus (walk ++ txn :: later) sys after /\
    scalar_exact_board_timer_effect sys_walk txn (scalar_clint_accepted_low_written sys_walk low) /\
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 source)
      (ST.Store ST.Data) ai false false false) (pre, before) sail_result sail_after trace.
Proof.
  intros eff ai before mem next bytes low txn high Hva Hactive Hplan Hsplit Htranslation Hwalk
    Hwidth Hwindow Haccept Hallow Hhart Hregions Hpmp Hlegal Hclint Hpage Htranslate Hlater.
  destruct (scalar_clint_translated_accepted_first_word cfg cs priv AccStore tlb va W8 4
    (next, 4%nat) walk pa tlb' Hplan Htranslation Hwidth Hwindow Haccept) as (_ & _ & Hpa).
  destruct (scalar_exact_board_clint_translated_accepted_low_store_physical
    pa source cs priv sys_walk translated Hpa Hallow Hhart Hregions Hpmp Hlegal Hclint)
    as (written & sys_written & tea & twrite & Hea & Hwrite & Hbus & Heffect & _ & Hrelated & _).
  rewrite scalar_clint_translated_accepted_low_source_txn in Hbus, Heffect.
  assert (Hstate : sys_written = scalar_clint_accepted_low_written sys_walk low)
    by (eapply scalar_clint_accepted_low_route_state; eassumption).
  subst sys_written.
  destruct (Hlater written tea twrite Hea Hwrite Hrelated) as (Hsource_later & Hroute_later & Hsail_later).
  destruct (scalar_exact_board_clint_translated_accepted_first_store cs priv tlb va W8 4
    (next, 4%nat) walk pa tlb' sys sys_walk after later source_result source
    Hva Hactive Hplan Htranslation Hwalk Hwidth Hwindow Haccept Hallow Hsource_later Hroute_later)
    as (_ & Hsource & Hroute).
  destruct (sail_clint_translated_native_first_store_two_pages va pa source ai
    pre translated written before mem sail_after sail_result tpage ttrans tea twrite tlater
    Hsplit Hpage Htranslate Hea Hwrite Hsail_later) as (trace & Hrun).
  exists trace. exact (conj Hsource (conj Hroute (conj Heffect Hrun))).
Qed.
