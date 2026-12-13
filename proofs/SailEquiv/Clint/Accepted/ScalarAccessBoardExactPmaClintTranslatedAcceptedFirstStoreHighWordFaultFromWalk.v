(** * A CLINT low-word commit followed by a translated high-word fault *)
From Stdlib Require Import List ZArith Znumtheory Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan Sv39EquivWalkRun
  SailIrqUpdate FenceEquiv PCBridge ClockBridge MemComposition ScalarAccessPaging
  ScalarPagingProfilePreservation SatpModePreservation ScalarAccessExecuteStore
  ScalarAccessVirtualWrite ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPma ScalarAccessSourceTranslation Sv39EquivWalkBody
  ScalarAccessBoardExactPmaClintTranslatedSecondRangeGeometry
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedSecondStoreWordFault
  ScalarAccessBoardExactPmaClintTranslatedWordStoreFaultFragment
  ScalarAccessBoardSourceTranslationFault ScalarAccessSourceRamTrace
  ScalarAccessBoardRamRoute ScalarAccessSourceBoardMacro BoardMmioTrace ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaTimerOutcome ClintEquiv_Profile
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreFromWalk.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_accepted_first_store_high_word_fault_from_walks
    h sys s va pa pa_high second walk_low walk_high tlb_mid tlb' (source : word64) :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let payload := le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes W8 source))) in
  let txn := (BusStore pa W4 payload, BusOk (Z_to_bv 64 0)) in
  let written := ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_written
    sys payload in
  let fault_va := fst second in
  let payload_high := le_bytes_to_word64 (firstn 4 (firstn 4 (skipn 4 (word_to_le_bytes W8 source)))) in
  let allowed_high := pmp_check (csr_pmp cs) eff pa_high W4 AccStore in
  let suffix := if allowed_high then [(BusStore pa_high W4 payload_high, BusFault)] else [] in
  let bus_trace := walk_low ++ txn :: walk_high ++ suffix in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa tlb_mid) ->
  scalar_uniform_width pa 4%nat = W4 ->
  scalar_clint_window pa 4 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  translate_addr_direct cfg cs tlb_mid priv AccStore fault_va walk_high (TransOk pa_high tlb') ->
  scalar_clint_window pa_high 4 ->
  (allowed_high = true -> scalar_clint_native_register_rejected pa_high W4) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk_low (sys_ram sys) (sys_ram sys) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk_high (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  R_hart h s -> R_clint_hart_zero (sys_clint sys) s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h -> hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated mid high ttrans_low ttrans_high trace,
    let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va in
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans_low /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr fault_va) (ST.Store ST.Data) (pmp_sail_priv eff))
      (mid, mem) (Values.Ok (ST.Physaddr pa_high, ST.PBMT_PMA, tt)) (high, mem) ttrans_high /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_low = walk_low /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_high = walk_high /\
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 source)
      (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg high, ctx, sail_pc high)))
      (high, mem) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
      bus_trace (StoreFault ExcStoreAccessFault fault_va [] tlb') /\
    bus_txns_step bus bus_trace sys written /\
    scalar_exact_board_timer_effect sys txn written /\
    board_mmio_trace board bus_trace = [txn] ++ board_mmio_trace board suffix /\
    R_hart (set_tlb h tlb') high /\
    R_scalar_direct_translation_cache tlb' high /\
    R_clint_hart_zero (sys_clint written) high /\
    (forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
      ST.register_lookup r high = ST.register_lookup r s).
Proof.
  intros cs priv tlb eff mem ai payload txn written fault_va payload_high allowed_high suffix bus_trace
    Hva Hactive Hplan Hlow Hwidth Hwindow Haccept Hallow Hhigh Hwindow_high Hreject_high
    Hram_low Hram_high Hsingle Hhart Hclint Hcache Hpaging Hsatp
    Hcontrols Hid Hlegal.
  destruct (scalar_exact_board_clint_translated_accepted_first_store_from_walk
    va pa second source h s tlb_mid walk_low sys Hplan Hlow Hram_low Hsingle Hwidth Hwindow
    Haccept Hallow Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
    as (translated & mid & ttrans_low & tlow & Htranslate_low & Hptw_low & Hrun_low
      & Hroute_low & Heffect & Hprojection_low & Hmid & Hcache_mid & Hclint_mid & Hframe).
  assert (Hcontrols_mid : scalar_exact_board_sv39_controls 0x80000000 mid).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hframe;
    unfold scalar_exact_board_sv39_control_registers in Hin;
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; discriminate. }
  assert (Halign_high : is_aligned pa_high W4 = true).
  { unfold is_aligned. apply bool_decide_true.
    pose proof (scalar_paged_second_range_page_aligned va W8 4%nat second Hplan) as Hpage_addr.
    pose proof (scalar_direct_translation_page_offset cfg cs priv AccStore tlb_mid
      fault_va walk_high pa_high tlb' Hhigh) as Hoffset.
    change (bv_unsigned (fst second) mod 4096 = 0) in Hpage_addr.
    change (bv_unsigned pa_high mod 4 = 0).
    unfold fault_va in Hoffset.
    clear - Hoffset Hpage_addr.
    rewrite (Znumtheory.Zmod_div_mod 4 4096) by (try lia; exists 1024; reflexivity).
    now rewrite Hoffset, Hpage_addr. }
  destruct Hcontrols_mid as [Hregions_mid Hhtif_mid Huser_mid Hsse_mid Hpbmt_mid].
  set (h_mid := set_tlb h tlb_mid).
  pose proof (scalar_paging_registers_from_hart h_mid mid eff Hmid Hpaging Hsatp) as Hprofile_mid.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; [reflexivity | apply Z.le_refl]).
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h_mid mid
    (sys_rom sys) (sys_ram sys) AccStore fault_va walk_high pa_high tlb'
    Hmid Hcache_mid Hprofile_mid Sv39PermStore (fun _ => Huser_mid) Hsse_mid Hpbmt_mid
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs fault_va mid (sys_ram sys)
      (scalar_exact_board_pte_pma_regions 0x80000000 0 mid Hsize Hregions_mid)
      (R_hart_pmp _ _ Hmid) Hlegal Hhtif_mid) Hhigh Hram_high)
    as (high & ttrans_high & Htranslate_high & Hptw_high & Hhigh_hart & Hhigh_cache & Hhigh_frame).
  change (R_hart (set_tlb h tlb') high) in Hhigh_hart.
  assert (Hid_high : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) high = Z_to_bv 64 0).
  { now rewrite Hhigh_frame, Hframe by discriminate. }
  assert (Hregions_high : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) high =
    scalar_exact_board_pma_regions 0x80000000).
  { now rewrite Hhigh_frame by discriminate. }
  assert (Hclint_high : R_clint_hart_zero (sys_clint written) high).
  { destruct Hclint_mid. constructor; rewrite Hhigh_frame by discriminate; assumption. }
  pose proof (scalar_paging_registers_from_hart (set_tlb h tlb') high eff Hhigh_hart Hpaging Hsatp)
    as Hprofile_high.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff high Hprofile_high) as (tpage_high & Hpage_high).
  rewrite Hactive in Hpage_high.
  assert (Hgva : Sail.access_is_gva ai = false).
  { unfold ai, Sail.access_is_gva. destruct eff; reflexivity. }
  set (ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va).
  assert (Hpayload_high : payload_high =
    le_bytes_to_word64 (firstn 4 (skipn 4 (word_to_le_bytes W8 source)))).
  { unfold payload_high. now rewrite firstn_firstn. }
  destruct (sail_clint_translated_word_store_fault_fragment fault_va pa_high payload_high cs priv
    sys mid high ai ttrans_high tpage_high Hwindow_high Halign_high Hreject_high eq_refl Hgva Hid_high
    Hregions_high (R_hart_pmp _ _ Hhigh_hart) Hlegal Htranslate_high Hpage_high)
    as (thigh & Hrun_high).
  rewrite Hpayload_high, <- scalar_clint_translated_high_word_payload in Hrun_high.
  destruct (scalar_paged_w8_first_four_split va second Hplan) as (Hsplit & Hsecond).
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpage & Hpage).
  rewrite Hactive in Hpage.
  assert (Hpriv : exists trace,
      sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
        (s, mem) (ST.register_lookup sail_priv_reg s) (s, mem) trace).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpriv as (tpriv & Hpriv).
  assert (Hrun : sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) 8
    (scalar_store_payload W8 source) (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg high, ctx, sail_pc high)))
    (high, mem) (tpriv ++ tpage ++ tlow ++ thigh)).
  { eapply (sail_vmem_write_addr_two_fragments handle ltac:(intros T e [regs memory]; reflexivity)
      (ST.Virtaddr va) W8 ai 4 (scalar_store_payload W8 source) (s, mem) (mid, mem)
      (high, mem) (ST.register_lookup sail_priv_reg s) _ tpriv tpage tlow thigh).
    - split; reflexivity.
    - exact Hpriv.
    - apply MemComposition.memory_trigger_before_disabled.
    - reflexivity.
    - exact Hsplit.
    - exact Hpage.
    - exact Hrun_low.
    - unfold fault_va in Hrun_high. rewrite Hsecond in Hrun_high.
      unfold ctx, fault_va. rewrite Hsecond. exact Hrun_high. }
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb_mid va pa AccStore
    walk_low sys Hsingle Hlow Hram_low) as Hwalk_low.
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb_mid tlb' fault_va pa_high AccStore
    walk_high written Hsingle Hhigh Hram_high) as Hwalk_high.
  destruct (scalar_exact_board_clint_translated_accepted_first_store_high_word_fault
    cs priv tlb va second walk_low pa tlb_mid walk_high pa_high tlb' sys sys written source
    Hva Hactive Hplan Hlow Hwalk_low Hwidth Hwindow Haccept Hallow
    Hhigh Hwalk_high Hwindow_high Hreject_high) as (_ & Hsource & Hroute).
  assert (Hprojection : board_mmio_trace board bus_trace = [txn] ++ board_mmio_trace board suffix).
  { assert (Htrace : bus_trace = (walk_low ++ [txn]) ++ (walk_high ++ suffix)).
    { unfold bus_trace. rewrite <- app_assoc. reflexivity. }
    transitivity (board_mmio_trace board ((walk_low ++ [txn]) ++ (walk_high ++ suffix))).
    - exact (f_equal (board_mmio_trace board) Htrace).
    - change (board_mmio_trace board (walk_low ++ [txn]) = [txn]) in Hprojection_low.
      transitivity (board_mmio_trace board (walk_low ++ [txn]) ++
        board_mmio_trace board (walk_high ++ suffix)).
      + apply board_mmio_trace_app.
      + apply f_equal2; [exact Hprojection_low|].
        exact (scalar_exact_board_translated_data_mmio_suffix cs priv tlb_mid tlb' fault_va pa_high AccStore
          walk_high suffix (sys_ram sys) Hhigh Hram_high). }
  assert (Hframe_high : forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
    ST.register_lookup r high = ST.register_lookup r s).
  { intros r Htlb Hmsip Hcmp Htime. now rewrite Hhigh_frame, Hframe. }
  exists translated, mid, high, ttrans_low, ttrans_high, (tpriv ++ tpage ++ tlow ++ thigh).
  refine (conj Htranslate_low (conj Htranslate_high (conj Hptw_low (conj Hptw_high (conj Hrun _))))).
  exact (conj Hsource (conj Hroute (conj Heffect (conj Hprojection
    (conj Hhigh_hart (conj Hhigh_cache (conj Hclint_high Hframe_high))))))).
Qed.
