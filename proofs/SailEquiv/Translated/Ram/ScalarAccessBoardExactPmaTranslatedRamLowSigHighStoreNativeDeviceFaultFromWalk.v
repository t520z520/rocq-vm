(** * A committed low RAM fragment followed by a one- or two-byte SIG store rejection *)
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
  ScalarAccessBoardExactPmaBareDeviceStore
  ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaClintTranslatedHighSigStoreFragment
  ScalarAccessBoardExactPmaClintTranslatedWordStoreFaultFragment
  ScalarAccessWriteRangeSource ScalarAccessStoreMacro
  ScalarAccessBoardExactPmaTranslatedHighSigStoreRejectedNativePayload
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreDeviceFaultClassified.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_ram_low_sig_high_store_native_device_fault_from_walks
    h sys s va pa len second w_high walk_low walk_high tlb_mid tlb' (source : word64) :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let low_bytes := firstn len (word_to_le_bytes W8 source) in
  let buffer := sbuf_enqueue_bytes_aux pa low_bytes in
  let ram_mid := mem_write_bytes (sys_ram sys) pa low_bytes in
  let mem_mid := mkSailPhysicalMemory (sys_rom sys) ram_mid in
  let written := scalar_source_board_ram sys ram_mid in
  let high_va := fst second in
  let pa_high := scalar_board_sig_version_write_pa_focused in
  let value := le_bytes_to_word64 (firstn (width_bytes w_high) (firstn (snd second) (skipn len (word_to_le_bytes W8 source)))) in
  let txn := (BusStore pa_high w_high value, BusFault) in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) high_va in
  let bus_trace := walk_low ++ scalar_drain_txns buffer ++ walk_high ++ [txn] in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, len); second] ->
  snd second = width_bytes w_high ->
  (w_high = W1 \/ w_high = W2) ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa tlb_mid) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
  translate_addr_direct cfg cs tlb_mid priv AccStore high_va walk_high (TransOk pa_high tlb') ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high (snd second) pma_mmio_attrs) = None ->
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
  exists mid high ttrans_low ttrans_high trace,
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (mid, mem) ttrans_low /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr high_va) (ST.Store ST.Data) (pmp_sail_priv eff))
      (mid, mem_mid) (Values.Ok (ST.Physaddr pa_high, ST.PBMT_PMA, tt)) (high, mem_mid) ttrans_high /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_low = walk_low /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_high = walk_high /\
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 source)
      (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg high, ctx, sail_pc high)))
      (high, mem_mid) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
      bus_trace (StoreFault ExcStoreAccessFault high_va [] tlb') /\
    bus_txns_step bus bus_trace sys written /\
    board_mmio_trace board bus_trace = [(BusStore pa_high w_high (mmio_store_word w_high value), BusFault)] /\
    R_hart (set_tlb h tlb') high /\
    R_scalar_direct_translation_cache tlb' high /\
    R_clint_hart_zero (sys_clint sys) high /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r high = ST.register_lookup r s).

Proof.
  intros cs priv tlb eff mem ai low_bytes buffer ram_mid mem_mid written high_va pa_high value txn ctx bus_trace
    Hva Hactive Hplan Hlen_second Hwidth Hlow Hallow_low Hrange_low Hhigh Hallow_high
    Hram_low Hram_high Hsingle Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal.
  destruct Hcontrols as [Hregions Hhtif Huser Hsse Hpbmt].
  destruct (scalar_paged_two_range_split va W8 len second Hplan) as (Hfirst & Hsplit & Hsecond).
  assert (Hsizes : (len = 7%nat /\ w_high = W1) \/ (len = 6%nat /\ w_high = W2)).
  { pose proof (f_equal snd Hsecond) as Hlengths.
    change (snd second = (8 - len)%nat) in Hlengths.
    change (0 < Z.of_nat len < 8) in Hfirst.
    assert (Hsum : (snd second + len = 8)%nat).
    { rewrite Hlengths. apply Nat.sub_add. clear - Hfirst. lia. }
    rewrite Hlen_second in Hsum. clear - Hsum Hwidth.
    destruct Hwidth as [-> | ->].
    - change (1 + len = 8)%nat in Hsum. left. split; [lia | reflexivity].
    - change (2 + len = 8)%nat in Hsum. right. split; [lia | reflexivity]. }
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
  assert (Hallow_low_nat : scalar_first_denied
    (scalar_physical_checks cs eff AccStore pa (Z.to_nat (Z.of_nat len)) pma_ram_attrs) = None).
  { now rewrite Nat2Z.id. }
  assert (Hrange_low_nat : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board)
    pa (Z.to_nat (Z.of_nat len)) = true).
  { now rewrite Nat2Z.id. }
  destruct (scalar_exact_board_split_store_low_ram_fragment
    0x80000000 cs priv tlb tlb_mid s mid (sys_rom sys) (sys_ram sys) va pa W8 (Z.of_nat len) ai
    (scalar_store_payload W8 source) walk_low ttrans_low Hsize
    Hfirst eq_refl Hlow Htranslate_low Hregions_mid Hhtif_mid
    (R_hart_pmp _ _ Hmid) Hlegal Hallow_low_nat Hrange_low_nat) as (tlow & Hpma & Hdrain & Hrun_low).
  cbv zeta in Hpma, Hdrain, Hrun_low.
  rewrite Nat2Z.id in Hpma, Hdrain, Hrun_low.
  rewrite scalar_store_payload_agrees in Hdrain, Hrun_low.
  change (bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    (scalar_drain_txns buffer) (sys_ram sys) ram_mid) in Hdrain.
  change (sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) (Z.of_nat len)
    (scalar_virtual_store_piece 8 (scalar_store_payload W8 source) 0 (Z.of_nat len))
    (ST.Store ST.Data) ai false false false) (s, mem) (Values.Ok true) (mid, mem_mid) tlow) in Hrun_low.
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
  assert (Hclint_high : R_clint_hart_zero (sys_clint sys) high).
  { destruct Hclint. constructor; rewrite Hhigh_frame, Hframe by discriminate; assumption. }
  pose proof (scalar_paging_registers_from_hart (set_tlb h tlb') high eff Hhigh_hart Hpaging Hsatp)
    as Hprofile_high.
  destruct (sail_scalar_is_vmem_active_board board mem_mid cs eff high Hprofile_high) as (tfault & Hfault).
  rewrite Hactive in Hfault.
  assert (Hgva : Sail.access_is_gva ai = false).
  { unfold ai, Sail.access_is_gva. destruct eff; reflexivity. }
  assert (Hrun_high : exists thigh, sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr high_va) (8 - Z.of_nat len)
      (scalar_virtual_store_piece 8 (scalar_store_payload W8 source) (Z.of_nat len) (8 - Z.of_nat len))
      (ST.Store ST.Data) ai false false false)
    (mid, mem_mid) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg high, ctx, sail_pc high)))
    (high, mem_mid) thigh).
  { assert (Hallow_native : pmp_check (csr_pmp cs) eff pa_high w_high AccStore = true).
    { rewrite Hlen_second in Hallow_high. unfold pa_high in *.
      destruct Hwidth as [-> | ->].
      - change ((if pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W1 AccStore
          then None else Some scalar_board_sig_version_write_pa_focused) = None) in Hallow_high.
        now destruct (pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W1 AccStore).
      - change ((if pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W2 AccStore
          then None else Some scalar_board_sig_version_write_pa_focused) = None) in Hallow_high.
        now destruct (pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W2 AccStore). }
    destruct Hsizes as [(-> & ->) | (-> & ->)].
    - exact (sail_sig_translated_store_version_native_payload_rejected high_va W1 _ ai cs priv written
        mid high ttrans_high tfault ltac:(discriminate) Hallow_native eq_refl Hgva Hid_high
        Hregions_high (R_hart_pmp _ _ Hhigh_hart) Hlegal Htranslate_high Hfault).
    - exact (sail_sig_translated_store_version_native_payload_rejected high_va W2 _ ai cs priv written
        mid high ttrans_high tfault ltac:(discriminate) Hallow_native eq_refl Hgva Hid_high
        Hregions_high (R_hart_pmp _ _ Hhigh_hart) Hlegal Htranslate_high Hfault). }
  destruct Hrun_high as (thigh & Hrun_high).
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
    (high, mem_mid) (tpriv ++ tpage ++ tlow ++ thigh)).
  { eapply (sail_vmem_write_addr_two_fragments handle ltac:(intros T e [regs memory]; reflexivity)
      (ST.Virtaddr va) W8 ai (Z.of_nat len) (scalar_store_payload W8 source) (s, mem) (mid, mem_mid)
      (high, mem_mid) (ST.register_lookup sail_priv_reg s) _ tpriv tpage tlow thigh).
    - exact Hfirst.
    - exact Hpriv.
    - apply MemComposition.memory_trigger_before_disabled.
    - reflexivity.
    - exact Hsplit.
    - exact Hpage.
    - exact Hrun_low.
    - unfold ctx, high_va in Hrun_high |- *. rewrite Hsecond in Hrun_high |- *.
      exact Hrun_high. }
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
  assert (Hhigh_width : scalar_uniform_width pa_high (snd second) = w_high).
  { rewrite Hlen_second. unfold pa_high. destruct Hwidth as [-> | ->]; reflexivity. }
  assert (Hpma_high : pma_check_range cfg pa_high (Z.of_nat (snd second)) AccStore false false
    = Some pma_mmio_attrs).
  { rewrite Hlen_second. unfold pa_high. destruct Hwidth as [-> | ->]; reflexivity. }
  assert (Hreject : scalar_uniform_width pa_high (snd second) <> W4).
  { rewrite Hhigh_width. destruct Hwidth as [-> | ->]; discriminate. }
  pose proof (scalar_exact_board_translated_ram_low_sig_high_store_device_fault_from_permission_checks
    cs priv tlb va W8 len second walk_low pa tlb_mid walk_high tlb' sys sys written written source
    Hactive Hplan Hlow Hpma Hallow_low Hwalk_low Hdrain_board Hhigh Hpma_high Hallow_high
    Hreject Hwalk_high) as [Hsource Hroute].
  set (chunk := scalar_uniform_width pa_high (snd second)).
  set (classified_trace := walk_low ++ scalar_drain_txns buffer ++ walk_high ++
    [(BusStore pa_high chunk (le_bytes_to_word64
      (firstn (width_bytes chunk) (firstn (snd second) (skipn len (word_to_le_bytes W8 source))))), BusFault)]).
  change (store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
    (word_to_le_bytes W8 source) classified_trace (StoreFault ExcStoreAccessFault high_va [] tlb')) in Hsource.
  change (bus_txns_step bus classified_trace sys written) in Hroute.
  assert (Htrace : classified_trace = bus_trace).
  { unfold classified_trace, chunk. now rewrite Hhigh_width. }
  rewrite Htrace in Hsource, Hroute.
  assert (Hproject_low : board_mmio_trace board walk_low = []).
  { pose proof (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb_mid va pa AccStore
      walk_low [] (sys_ram sys) Hlow Hram_low) as Hproject. now rewrite app_nil_r in Hproject. }
  assert (Hdrain_range : Forall
      (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) (scalar_drain_txns buffer)).
  { eapply Forall_impl; [|exact Hdrain_requests]. intros t Hreq. exact (proj1 Hreq). }
  assert (Hproject_drain : board_mmio_trace board (scalar_drain_txns buffer) = []).
  { exact (sail_board_ram_traffic_projects_empty 0x80000000 _ Hdrain_range). }
  assert (Hproject_tail : board_mmio_trace board walk_high = []).
  { pose proof (scalar_exact_board_translated_data_mmio_suffix cs priv tlb_mid tlb' high_va pa_high
      AccStore walk_high [] ram_mid Hhigh Hram_high) as Hproject. now rewrite app_nil_r in Hproject. }
  assert (Hprojection : board_mmio_trace board bus_trace = [(BusStore pa_high w_high (mmio_store_word w_high value), BusFault)]).
  { unfold bus_trace. rewrite (board_mmio_trace_app board walk_low), Hproject_low.
    cbn [app]. rewrite (board_mmio_trace_app board (scalar_drain_txns buffer)), Hproject_drain.
    rewrite (board_mmio_trace_app board walk_high), Hproject_tail.
    unfold txn, pa_high. destruct Hwidth as [-> | ->]; reflexivity. }
  exists mid, high, ttrans_low, ttrans_high, (tpriv ++ tpage ++ tlow ++ thigh).
  refine (conj Htranslate_low (conj Htranslate_high (conj Hptw_low (conj Hptw_high (conj Hrun _))))).
  split; [exact Hsource|]. split; [exact Hroute|].
  split; [exact Hprojection|].
  split; [exact Hhigh_hart|]. split; [exact Hhigh_cache|].
  split; [exact Hclint_high|].
  intros r Htlb. now rewrite Hhigh_frame, Hframe.
Qed.
