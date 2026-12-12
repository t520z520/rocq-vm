(** * A committed low RAM fragment followed by an aligned nonstandard high CLINT protection fault *)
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
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeDevicePhysical
  ScalarAccessBoardExactPmaClintTranslatedStoreValueFaultFragment
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreDeviceFault
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmaFault
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondStoreAfterRam
  ScalarAccessBoardExactPmaBareDeviceStore
  ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaClintTranslatedHighSigStoreFragment
  ScalarAccessBoardExactPmaClintTranslatedWordStoreFaultFragment
  ScalarAccessFaultAddress
  ScalarAccessAlignedVirtualLoad
  ScalarAccessWriteRangeSource ScalarAccessStoreMacro
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeNonstandard
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaTranslatedRamLowHighProtectionStore
  ScalarAccessSourceGeometry.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_ram_low_clint_high_store_native_device_fault_from_walks_width
    w h sys s va pa pa_high len second walk_low walk_high tlb_mid tlb' (source : word64) :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let low_bytes := firstn len (word_to_le_bytes w source) in
  let buffer := sbuf_enqueue_bytes_aux pa low_bytes in
  let ram_mid := mem_write_bytes (sys_ram sys) pa low_bytes in
  let mem_mid := mkSailPhysicalMemory (sys_rom sys) ram_mid in
  let written := scalar_source_board_ram sys ram_mid in
  let high_va := fst second in
  let chunk := scalar_uniform_width pa_high (snd second) in
  let payload_high := le_bytes_to_word64
    (firstn (width_bytes chunk) (firstn (snd second) (skipn len (word_to_le_bytes w source)))) in
  let txn := (BusStore pa_high chunk payload_high, BusFault) in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) high_va in
  let bus_trace := walk_low ++ scalar_drain_txns buffer ++ walk_high ++ [txn] in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  scalar_clint_window pa_high (Z.of_nat (snd second)) ->
  scalar_aligned_odd_range pa_high (snd second) = false ->
  scalar_clint_native_register_rejected pa_high (scalar_uniform_width pa_high (snd second)) ->
  (forall i, (i < snd second / width_bytes (scalar_uniform_width pa_high (snd second)))%nat ->
    pmp_check (csr_pmp cs) eff
      (bv_add_Z pa_high (Z.of_nat i * width_bytes_Z (scalar_uniform_width pa_high (snd second))))
      (scalar_uniform_width pa_high (snd second)) AccStore = true) ->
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
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) (scalar_store_payload w source)
      (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg high, ctx, sail_pc high)))
      (high, mem_mid) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
      bus_trace (StoreFault ExcStoreAccessFault high_va [] tlb') /\
    bus_txns_step bus bus_trace sys written /\
    board_mmio_trace board bus_trace =
      [(BusStore pa_high chunk (mmio_store_word chunk payload_high), BusFault)] /\
    R_hart (set_tlb h tlb') high /\
    R_scalar_direct_translation_cache tlb' high /\
    R_clint_hart_zero (sys_clint sys) high /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r high = ST.register_lookup r s).

Proof.
  intros cs priv tlb eff mem ai low_bytes buffer ram_mid mem_mid written high_va chunk payload_high txn ctx bus_trace
    Hva Hactive Hplan Hwindow Hodd Hnative Hpermit_high Hlow Hallow_low Hrange_low Hhigh Hallow_high
    Hram_low Hram_high Hsingle Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal.
  destruct Hcontrols as [Hregions Hhtif Huser Hsse Hpbmt].
  destruct (scalar_paged_two_range_split va w len second Hplan) as (Hfirst & Hsplit & Hsecond).
  assert (Hhigh_width : width_bytes_Z w - Z.of_nat len = Z.of_nat (snd second)).
  { pose proof (f_equal snd Hsecond) as Hlengths.
    change (snd second = (width_bytes w - len)%nat) in Hlengths.
    change (0 < Z.of_nat len < Z.of_nat (width_bytes w)) in Hfirst.
    rewrite Hlengths, Nat2Z.inj_sub by lia. reflexivity. }
  assert (Hhigh_length : (1 <= snd second <= 8)%nat).
  { change (0 < Z.of_nat len < Z.of_nat (width_bytes w)) in Hfirst.
    unfold width_bytes_Z in Hhigh_width.
    assert (Hbound : Z.of_nat (width_bytes w) <= 8)
      by (destruct w; cbn [width_bytes]; lia).
    lia. }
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
    0x80000000 cs priv tlb tlb_mid s mid (sys_rom sys) (sys_ram sys) va pa w (Z.of_nat len) ai
    (scalar_store_payload w source) walk_low ttrans_low Hsize
    Hfirst eq_refl Hlow Htranslate_low Hregions_mid Hhtif_mid
    (R_hart_pmp _ _ Hmid) Hlegal Hallow_low_nat Hrange_low_nat) as (tlow & Hpma & Hdrain & Hrun_low).
  cbv zeta in Hpma, Hdrain, Hrun_low.
  rewrite Nat2Z.id in Hpma, Hdrain, Hrun_low.
  rewrite scalar_store_payload_agrees in Hdrain, Hrun_low.
  change (bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    (scalar_drain_txns buffer) (sys_ram sys) ram_mid) in Hdrain.
  change (sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) (Z.of_nat len)
    (scalar_virtual_store_piece (width_bytes_Z w) (scalar_store_payload w source) 0 (Z.of_nat len))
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
    (Sail.translate_and_write_value (ST.Virtaddr high_va) (width_bytes_Z w - Z.of_nat len)
      (scalar_virtual_store_piece (width_bytes_Z w) (scalar_store_payload w source) (Z.of_nat len) (width_bytes_Z w - Z.of_nat len))
      (ST.Store ST.Data) ai false false false)
    (mid, mem_mid) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg high, ctx, sail_pc high)))
    (high, mem_mid) thigh).
  { generalize (scalar_virtual_store_piece (width_bytes_Z w) (scalar_store_payload w source)
      (Z.of_nat len) (width_bytes_Z w - Z.of_nat len)).
    rewrite Hhigh_width. intro data.
    destruct (scalar_exact_board_clint_first_range_store_device_fault
      pa_high (snd second) data cs priv written high Hhigh_length Hwindow Hodd Hnative
      Hid_high Hregions_high (R_hart_pmp _ _ Hhigh_hart) Hlegal Hpermit_high)
      as (tea & tchecked & Hea & Hchecked).
    assert (Hwrite : exists twrite, sail_run handle
      (Sail.mem_write_value (ST.Physaddr pa_high) (Z.of_nat (snd second)) data
        (ST.AccessInfo_eff_privilege ai) (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (high, mem_mid) (Values.Err (ST.Physaddr pa_high, ST.E_SAMO_Access_Fault tt))
      (high, mem_mid) twrite).
    { unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
      exists (tchecked ++ []). eapply sail_run_bind; [exact Hchecked|constructor]. }
    destruct Hwrite as (twrite & Hwrite).
    assert (Htarget : scalar_fault_address high_va pa_high pa_high = high_va).
    { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
    pose proof (sail_scalar_fault_address_paged handle ai high_va pa_high pa_high
      (high, mem_mid) tfault Hfault) as Haddr.
    rewrite Htarget in Haddr.
    exact (sail_clint_translated_store_value_fault_fragment board high_va pa_high pa_high high_va
      (Z.of_nat (snd second)) data ai mid high high mem_mid mem_mid
      ttrans_high tea twrite tfault Hgva Htranslate_high Hea Hwrite Haddr). }
  destruct Hrun_high as (thigh & Hrun_high).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpage & Hpage).
  rewrite Hactive in Hpage.
  assert (Hpriv : exists trace,
      sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
        (s, mem) (ST.register_lookup sail_priv_reg s) (s, mem) trace).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpriv as (tpriv & Hpriv).
  assert (Hrun : sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w)
    (scalar_store_payload w source) (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg high, ctx, sail_pc high)))
    (high, mem_mid) (tpriv ++ tpage ++ tlow ++ thigh)).
  { eapply (sail_vmem_write_addr_two_fragments handle ltac:(intros T e [regs memory]; reflexivity)
      (ST.Virtaddr va) w ai (Z.of_nat len) (scalar_store_payload w source) (s, mem) (mid, mem_mid)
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
  assert (Hpma_high : pma_check_range cfg pa_high (Z.of_nat (snd second)) AccStore false false
    = Some pma_mmio_attrs).
  { apply scalar_clint_window_pma; [lia | exact Hwindow | now right]. }
  assert (Hhigh_size : (0 < snd second)%nat) by lia.
  destruct (scalar_physical_checks_permitted_head cs eff AccStore pa_high (snd second)
    pma_mmio_attrs Hhigh_size Hallow_high) as (tail_high & Hchecks_high & Htail_high).
  assert (Hfaultaddr : scalar_fault_address high_va pa_high pa_high = high_va).
  { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
  assert (Hsource_high : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb_mid
    [second] (skipn len (word_to_le_bytes w source)) (walk_high ++ [txn])
    (StoreFault ExcStoreAccessFault high_va [] tlb')).
  { replace second with (high_va, snd second) at 1 by (unfold high_va; destruct second; reflexivity).
    rewrite <- Hfaultaddr at 2.
    eapply ScalarWriteRangesBusFault with (pa := pa_high) (attrs := pma_mmio_attrs)
      (ts1 := walk_high) (ts2 := [txn]).
    - exact Hhigh.
    - exact Hpma_high.
    - cbv beta iota zeta. fold eff. exact Hallow_high.
    - cbv beta iota zeta. fold eff. rewrite Hchecks_high.
      exists (Some pa_high), [txn]. split; [apply ScalarWriteIoFault|split; reflexivity]. }
  assert (Hmisaligned : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate. }
  assert (Hsource : store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
      (word_to_le_bytes w source) bus_trace (StoreFault ExcStoreAccessFault high_va [] tlb')).
  { unfold store_scalar_using. rewrite Hmisaligned.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) (word_to_le_bytes w source)
      bus_trace (StoreFault ExcStoreAccessFault high_va [] tlb')).
    rewrite Hactive, Hplan. unfold bus_trace.
    eapply scalar_ram_write_range_prepend with (pa := pa) (len := len) (tlb' := tlb_mid)
      (attrs := pma_ram_attrs).
    - exact Hlow.
    - exact Hpma.
    - reflexivity.
    - exact Hallow_low.
    - exact Hsource_high. }
  assert (Hfirst_window : scalar_clint_window pa_high (width_bytes_Z chunk)).
  { pose proof (scalar_uniform_width_covers pa_high (snd second)) as Hcovers.
    cbv zeta in Hcovers.
    change ((snd second / width_bytes chunk) * width_bytes chunk = snd second)%nat in Hcovers.
    destruct chunk; cbv [width_bytes width_bytes_Z] in *;
      unfold scalar_clint_window in *; lia. }
  assert (Hroute : bus_txns_step bus bus_trace sys written).
  { unfold bus_trace. eapply bus_txns_step_append; [exact Hwalk_low|].
    eapply bus_txns_step_append; [exact Hdrain_board|].
    eapply bus_txns_step_append; [exact Hwalk_high|].
    unfold bus, txn. destruct written as [harts rom ram clint plic uart blk sig].
    econstructor; [eapply Route_CLINT|constructor].
    - change (range_contains 0x02000000 0xC0000 pa_high chunk = true).
      apply bool_decide_true. exact Hfirst_window.
    - change (sail_clint_transaction 0x02000000 0xC0000
        (BusStore pa_high chunk payload_high) clint = (BusFault, clint)).
      unfold chunk, sail_clint_transaction.
      unfold scalar_clint_native_register_rejected in Hnative.
      rewrite Hnative. reflexivity. }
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
  assert (Hprojection : board_mmio_trace board bus_trace =
      [(BusStore pa_high chunk (mmio_store_word chunk payload_high), BusFault)]).
  { unfold bus_trace. rewrite (board_mmio_trace_app board walk_low), Hproject_low.
    cbn [app]. rewrite (board_mmio_trace_app board (scalar_drain_txns buffer)), Hproject_drain.
    rewrite (board_mmio_trace_app board walk_high), Hproject_tail.
    apply scalar_exact_board_clint_singleton_store_projection.
    apply Hfirst_window. }
  exists mid, high, ttrans_low, ttrans_high, (tpriv ++ tpage ++ tlow ++ thigh).
  refine (conj Htranslate_low (conj Htranslate_high (conj Hptw_low (conj Hptw_high (conj Hrun _))))).
  split; [exact Hsource|]. split; [exact Hroute|].
  split; [exact Hprojection|].
  split; [exact Hhigh_hart|]. split; [exact Hhigh_cache|].
  split; [exact Hclint_high|].
  intros r Htlb. now rewrite Hhigh_frame, Hframe.
Qed.
