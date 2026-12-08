(** * A RAM low store committed before the high CLINT page walk *)
From Stdlib Require Import List ZArith Znumtheory Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessBoardClintHartFrame RamChunks HartStateEquiv PmpEquiv Sv39EquivPmpScan Sv39EquivWalkRun
  SailIrqUpdate FenceEquiv PCBridge ClockBridge MemComposition ScalarAccessPaging
  ScalarPagingProfilePreservation SatpModePreservation ScalarAccessExecuteStore
  ScalarAccessVirtualWrite ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPma ScalarAccessSourceTranslation Sv39EquivWalkBody
  ScalarAccessBoardExactPmaClintTranslatedSecondRangeGeometry
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondStore
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondStoreFragment
  ScalarAccessBoardSourceTranslationFault ScalarAccessSourceRamTrace
  ScalarAccessBoardRamRoute ScalarAccessSourceBoardMacro BoardMmioTrace ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaTimerOutcome ClintEquiv_Profile
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmaFault
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondStoreAfterRam
  ScalarAccessBoardExactPmaBareDeviceStore.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_ram_low_clint_high_store_from_walks
    h sys s va pa pa_high second walk_low walk_high tlb_mid tlb' (source : word64) :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let low_bytes := firstn 4 (word_to_le_bytes W8 source) in
  let buffer := sbuf_enqueue_bytes_aux pa low_bytes in
  let ram_mid := mem_write_bytes (sys_ram sys) pa low_bytes in
  let mem_mid := mkSailPhysicalMemory (sys_rom sys) ram_mid in
  let written := scalar_source_board_ram sys ram_mid in
  let high_va := fst second in
  let payload_high := le_bytes_to_word64 (firstn 4 (firstn 4 (skipn 4 (word_to_le_bytes W8 source)))) in
  let allowed_high := pmp_check (csr_pmp cs) eff pa_high W4 AccStore in
  let txn_high := (BusStore pa_high W4 payload_high, BusOk (Z_to_bv 64 0)) in
  let bus_trace := walk_low ++ scalar_drain_txns buffer ++ walk_high ++ [txn_high] in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa tlb_mid) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa 4 pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 4 = true ->
  translate_addr_direct cfg cs tlb_mid priv AccStore high_va walk_high (TransOk pa_high tlb') ->
  scalar_clint_window pa_high 4 ->
  ~ scalar_clint_native_register_rejected pa_high W4 ->
  allowed_high = true ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk_low (sys_ram sys) (sys_ram sys) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk_high ram_mid ram_mid ->
  scalar_source_single_hart sys ->
  R_hart h s -> R_clint_hart_zero (sys_clint sys) s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h -> hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists mid high final committed ttrans_low ttrans_high trace,
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (mid, mem) ttrans_low /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr high_va) (ST.Store ST.Data) (pmp_sail_priv eff))
      (mid, mem_mid) (Values.Ok (ST.Physaddr pa_high, ST.PBMT_PMA, tt)) (high, mem_mid) ttrans_high /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_low = walk_low /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_high = walk_high /\
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 source)
      (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Ok true) (final, mem_mid) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
      bus_trace (StoreOk [] tlb') /\
    bus_txns_step bus bus_trace sys committed /\
    scalar_exact_board_timer_effect written txn_high committed /\
    board_mmio_trace board bus_trace = [txn_high] /\
    R_hart (set_tlb h tlb') final /\
    R_scalar_direct_translation_cache tlb' final /\
    R_clint_hart_zero (sys_clint committed) final /\
    committed = BuildSysState (sys_harts sys) (sys_rom sys) ram_mid (sys_clint committed)
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys) /\
    (forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
      ST.register_lookup r final = ST.register_lookup r s).

Proof.
  intros cs priv tlb eff mem ai low_bytes buffer ram_mid mem_mid written high_va payload_high allowed_high txn_high bus_trace
    Hva Hactive Hplan Hlow Hallow_low Hrange_low Hhigh Hwindow_high Haccept_high Hallow_high
    Hram_low Hram_high Hsingle Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal.
  destruct Hcontrols as [Hregions Hhtif Huser Hsse Hpbmt].
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; [reflexivity | apply Z.le_refl]).
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h s
    (sys_rom sys) (sys_ram sys) AccStore va walk_low pa tlb_mid
    Hhart Hcache Hprofile Sv39PermStore (fun _ => Huser) Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va s (sys_ram sys)
      (scalar_exact_board_pte_pma_regions 0x80000000 0 s Hsize Hregions)
      (R_hart_pmp _ _ Hhart) Hlegal Hhtif) Hlow Hram_low)
    as (mid & ttrans_low & Htranslate_low & Hptw_low & Hmid & Hcache_mid & Hframe).
  assert (Hregions_mid : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) mid =
    scalar_exact_board_pma_regions 0x80000000) by (now rewrite Hframe by discriminate).
  assert (Hhtif_mid : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) mid = None)
    by (now rewrite Hframe by discriminate).
  destruct (scalar_exact_board_split_store_low_ram_fragment
    0x80000000 cs priv tlb tlb_mid s mid (sys_rom sys) (sys_ram sys) va pa W8 4 ai
    (scalar_store_payload W8 source) walk_low ttrans_low Hsize
    ltac:(split; reflexivity) eq_refl Hlow Htranslate_low Hregions_mid Hhtif_mid
    (R_hart_pmp _ _ Hmid) Hlegal Hallow_low Hrange_low) as (tlow & Hpma & Hdrain & Hrun_low).
  rewrite scalar_device_store_payload_w8 in Hdrain.
  assert (Hlow_bytes : firstn 4 (bv_to_little_endian 8 8 (bv_unsigned (scalar_store_payload W8 source))) =
    low_bytes).
  { rewrite scalar_device_store_payload_w8. reflexivity. }
  cbv beta iota zeta in Hrun_low.
  change (sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) 4
    (scalar_virtual_store_piece 8 (scalar_store_payload W8 source) 0 4)
    (ST.Store ST.Data) ai false false false) (s, mem) (Values.Ok true)
    (mid, mkSailPhysicalMemory (sys_rom sys) (mem_write_bytes (sys_ram sys) pa
      (firstn 4 (bv_to_little_endian 8 8 (bv_unsigned (scalar_store_payload W8 source)))))) tlow)
    in Hrun_low.
  rewrite Hlow_bytes in Hrun_low.
  change (bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    (scalar_drain_txns buffer) (sys_ram sys) ram_mid) in Hdrain.
  change (sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) 4
    (scalar_virtual_store_piece 8 (scalar_store_payload W8 source) 0 4)
    (ST.Store ST.Data) ai false false false) (s, mem) (Values.Ok true) (mid, mem_mid) tlow) in Hrun_low.
  assert (Hrem_high : Z.rem (bv_unsigned pa_high) 4 = 0).
  { pose proof (scalar_paged_second_range_page_aligned va W8 4%nat second Hplan) as Hpage_addr.
    pose proof (scalar_direct_translation_page_offset cfg cs priv AccStore tlb_mid
      high_va walk_high pa_high tlb' Hhigh) as Hoffset.
    change (bv_unsigned (fst second) mod 4096 = 0) in Hpage_addr.
    unfold high_va in Hoffset. clear - Hoffset Hpage_addr.
    rewrite Z.rem_mod_nonneg; [|pose proof (bv_unsigned_in_range 64 pa_high); lia|lia].
    rewrite (Znumtheory.Zmod_div_mod 4 4096) by (try lia; exists 1024; reflexivity).
    now rewrite Hoffset, Hpage_addr. }
  set (h_mid := set_tlb h tlb_mid).
  pose proof (scalar_paging_registers_from_hart h_mid mid eff Hmid Hpaging Hsatp) as Hprofile_mid.
  assert (Huser_mid : pmp_sail_priv eff = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) mid) =
      MachineWord.N_to_word 1 0).
  { intro Hpriv. rewrite Hframe by discriminate. exact Huser. }
  assert (Hsse_mid : Sail._get_MEnvcfg_SSE
    (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) mid) = MachineWord.N_to_word 1 0)
    by (now rewrite Hframe by discriminate).
  assert (Hpbmt_mid : Sail._get_MEnvcfg_PBMTE
    (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) mid) = MachineWord.N_to_word 1 0)
    by (now rewrite Hframe by discriminate).
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h_mid mid
    (sys_rom sys) ram_mid AccStore high_va walk_high pa_high tlb'
    Hmid Hcache_mid Hprofile_mid Sv39PermStore Huser_mid Hsse_mid Hpbmt_mid
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs high_va mid ram_mid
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
  { destruct Hclint. constructor; rewrite Hhigh_frame, Hframe by discriminate; assumption. }
  destruct (sail_clint_translated_accepted_high_store_fragment high_va pa_high source cs priv
    written mid high ai ttrans_high Hwindow_high Hrem_high Haccept_high Hallow_high eq_refl Hid_high
    Hregions_high (R_hart_pmp _ _ Hhigh_hart) Hlegal Hclint_high Htranslate_high)
    as (final & committed & thigh & Hrun_high & Hroute_high & Heffect_high & Hprojection_high
      & Hclint_final & Hcommitted & Hwrite_frame).
  destruct (scalar_paged_w8_first_four_split va second Hplan) as (Hsplit & Hsecond).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpage & Hpage).
  rewrite Hactive in Hpage.
  assert (Hpriv : exists trace,
      sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
        (s, mem) (ST.register_lookup sail_priv_reg s) (s, mem) trace).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpriv as (tpriv & Hpriv).
  assert (Hrun : sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) 8
    (scalar_store_payload W8 source) (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Ok true)
    (final, mem_mid) (tpriv ++ tpage ++ tlow ++ thigh)).
  { eapply (sail_vmem_write_addr_two_fragments handle ltac:(intros T e [regs memory]; reflexivity)
      (ST.Virtaddr va) W8 ai 4 (scalar_store_payload W8 source) (s, mem) (mid, mem_mid)
      (final, mem_mid) (ST.register_lookup sail_priv_reg s) _ tpriv tpage tlow thigh).
    - split; reflexivity.
    - exact Hpriv.
    - apply MemComposition.memory_trigger_before_disabled.
    - reflexivity.
    - exact Hsplit.
    - exact Hpage.
    - exact Hrun_low.
    - unfold high_va in Hrun_high. rewrite Hsecond in Hrun_high. exact Hrun_high. }
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb_mid va pa AccStore
    walk_low sys Hsingle Hlow Hram_low) as Hwalk_low.
  assert (Hdrain_requests : scalar_ram_macro_requests board (scalar_drain_txns buffer)).
  { eapply scalar_successful_ram_transactions_routable.
    - apply scalar_drain_trace_succeeds.
    - exact Hdrain. }
  assert (Hdrain_board : bus_txns_step bus (scalar_drain_txns buffer) sys written).
  { exact (scalar_sail_board_ram_trace_routes 0x80000000 _ _ _ Hsingle Hdrain_requests Hdrain). }
  assert (Hsingle_written : scalar_source_single_hart written) by exact Hsingle.
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb_mid tlb' high_va pa_high AccStore
    walk_high written Hsingle_written Hhigh Hram_high) as Hwalk_high.
  destruct (scalar_exact_board_translated_ram_low_clint_high_store
    cs priv tlb va second walk_low pa tlb_mid walk_high pa_high tlb' sys sys written written source
    Hva Hactive Hplan Hlow Hpma Hallow_low Hwalk_low Hdrain_board Hhigh
    Hwindow_high Haccept_high Hallow_high Hwalk_high) as (offset & _ & Hsource & _).
  assert (Htail : bus_txns_step bus (walk_high ++ [txn_high]) written committed).
  { eapply bus_txns_step_append; [exact Hwalk_high|].
    econstructor; [exact Hroute_high|constructor]. }
  assert (Hroute : bus_txns_step bus bus_trace sys committed).
  { unfold bus_trace. eapply bus_txns_step_append; [exact Hwalk_low|].
    eapply bus_txns_step_append; [exact Hdrain_board|exact Htail]. }
  assert (Hproject_low : board_mmio_trace board walk_low = []).
  { pose proof (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb_mid va pa AccStore
      walk_low [] (sys_ram sys) Hlow Hram_low) as Hproject. now rewrite app_nil_r in Hproject. }
  assert (Hdrain_range : Forall
      (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) (scalar_drain_txns buffer)).
  { eapply Forall_impl; [|exact Hdrain_requests]. intros t Hreq. exact (proj1 Hreq). }
  assert (Hproject_drain : board_mmio_trace board (scalar_drain_txns buffer) = []).
  { exact (sail_board_ram_traffic_projects_empty 0x80000000 _ Hdrain_range). }
  assert (Hproject_tail : board_mmio_trace board (walk_high ++ [txn_high]) = [txn_high]).
  { exact (eq_trans
      (scalar_exact_board_translated_data_mmio_suffix cs priv tlb_mid tlb' high_va pa_high
        AccStore walk_high [txn_high] ram_mid Hhigh Hram_high) Hprojection_high). }
  assert (Hprojection : board_mmio_trace board bus_trace = [txn_high]).
  { unfold bus_trace. rewrite (board_mmio_trace_app board walk_low), Hproject_low.
    cbn [app]. rewrite (board_mmio_trace_app board (scalar_drain_txns buffer)), Hproject_drain.
    exact Hproject_tail. }
  assert (Hfinal_hart : R_hart (set_tlb h tlb') final).
  { eapply R_hart_frame_clint; [exact Hhigh_hart|].
    intros q Htime Hcmp Hmsip. now apply Hwrite_frame. }
  assert (Hfinal_cache : R_scalar_direct_translation_cache tlb' final).
  { apply (scalar_direct_cache_lookup_frame tlb' high);
      [apply Hwrite_frame; discriminate|exact Hhigh_cache]. }
  assert (Hcommitted_sys : committed = BuildSysState (sys_harts sys) (sys_rom sys) ram_mid
    (sys_clint committed) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)).
  { rewrite Hcommitted at 1. reflexivity. }
  exists mid, high, final, committed, ttrans_low, ttrans_high, (tpriv ++ tpage ++ tlow ++ thigh).
  refine (conj Htranslate_low (conj Htranslate_high (conj Hptw_low (conj Hptw_high (conj Hrun _))))).
  split; [exact Hsource|]. split; [exact Hroute|].
  split; [exact Heffect_high|]. split; [exact Hprojection|].
  split; [exact Hfinal_hart|]. split; [exact Hfinal_cache|].
  split; [exact Hclint_final|]. split; [exact Hcommitted_sys|].
  intros r Htlb Hmsip Hcmp Htime. now rewrite Hwrite_frame, Hhigh_frame, Hframe.
Qed.
