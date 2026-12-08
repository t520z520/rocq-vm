(** * Two committed CLINT words after separate translated walks *)
From Stdlib Require Import List ZArith Znumtheory Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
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
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreFromWalk.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_accepted_two_store_words_from_walks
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
  let high_va := fst second in
  let payload_high := le_bytes_to_word64 (firstn 4 (firstn 4 (skipn 4 (word_to_le_bytes W8 source)))) in
  let allowed_high := pmp_check (csr_pmp cs) eff pa_high W4 AccStore in
  let txn_high := (BusStore pa_high W4 payload_high, BusOk (Z_to_bv 64 0)) in
  let bus_trace := walk_low ++ txn :: walk_high ++ [txn_high] in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa tlb_mid) ->
  scalar_uniform_width pa 4%nat = W4 ->
  scalar_clint_window pa 4 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  translate_addr_direct cfg cs tlb_mid priv AccStore high_va walk_high (TransOk pa_high tlb') ->
  scalar_clint_window pa_high 4 ->
  ~ scalar_clint_native_register_rejected pa_high W4 ->
  allowed_high = true ->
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
  exists translated mid high final committed ttrans_low ttrans_high trace,
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans_low /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr high_va) (ST.Store ST.Data) (pmp_sail_priv eff))
      (mid, mem) (Values.Ok (ST.Physaddr pa_high, ST.PBMT_PMA, tt)) (high, mem) ttrans_high /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_low = walk_low /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_high = walk_high /\
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 source)
      (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Ok true) (final, mem) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
      bus_trace (StoreOk [] tlb') /\
    bus_txns_step bus bus_trace sys committed /\
    scalar_exact_board_timer_effect sys txn written /\
    scalar_exact_board_timer_effect written txn_high committed /\
    board_mmio_trace board bus_trace = [txn; txn_high] /\
    R_hart (set_tlb h tlb') final /\
    R_scalar_direct_translation_cache tlb' final /\
    R_clint_hart_zero (sys_clint committed) final /\
    committed = BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint committed)
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys) /\
    (forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
      ST.register_lookup r final = ST.register_lookup r s).

Proof.
  intros cs priv tlb eff mem ai payload txn written high_va payload_high allowed_high txn_high bus_trace
    Hva Hactive Hplan Hlow Hwidth Hwindow Haccept Hallow Hhigh Hwindow_high Haccept_high Hallow_high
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
  assert (Hrem_high : Z.rem (bv_unsigned pa_high) 4 = 0).
  { pose proof (scalar_paged_second_range_page_aligned va W8 4%nat second Hplan) as Hpage_addr.
    pose proof (scalar_direct_translation_page_offset cfg cs priv AccStore tlb_mid
      high_va walk_high pa_high tlb' Hhigh) as Hoffset.
    change (bv_unsigned (fst second) mod 4096 = 0) in Hpage_addr.
    unfold high_va in Hoffset. clear - Hoffset Hpage_addr.
    rewrite Z.rem_mod_nonneg; [|pose proof (bv_unsigned_in_range 64 pa_high); lia|lia].
    rewrite (Znumtheory.Zmod_div_mod 4 4096) by (try lia; exists 1024; reflexivity).
    now rewrite Hoffset, Hpage_addr. }
  destruct Hcontrols_mid as [Hregions_mid Hhtif_mid Huser_mid Hsse_mid Hpbmt_mid].
  set (h_mid := set_tlb h tlb_mid).
  pose proof (scalar_paging_registers_from_hart h_mid mid eff Hmid Hpaging Hsatp) as Hprofile_mid.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; [reflexivity | apply Z.le_refl]).
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h_mid mid
    (sys_rom sys) (sys_ram sys) AccStore high_va walk_high pa_high tlb'
    Hmid Hcache_mid Hprofile_mid Sv39PermStore (fun _ => Huser_mid) Hsse_mid Hpbmt_mid
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs high_va mid (sys_ram sys)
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
  destruct (sail_clint_translated_accepted_high_store_fragment high_va pa_high source cs priv
    written mid high ai ttrans_high Hwindow_high Hrem_high Haccept_high Hallow_high eq_refl Hid_high
    Hregions_high (R_hart_pmp _ _ Hhigh_hart) Hlegal Hclint_high Htranslate_high)
    as (final & committed & thigh & Hrun_high & Hroute_high & Heffect_high & Hprojection_high
      & Hclint_final & Hcommitted & Hwrite_frame).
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
    (s, mem) (Values.Ok true)
    (final, mem) (tpriv ++ tpage ++ tlow ++ thigh)).
  { eapply (sail_vmem_write_addr_two_fragments handle ltac:(intros T e [regs memory]; reflexivity)
      (ST.Virtaddr va) W8 ai 4 (scalar_store_payload W8 source) (s, mem) (mid, mem)
      (final, mem) (ST.register_lookup sail_priv_reg s) _ tpriv tpage tlow thigh).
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
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb_mid tlb' high_va pa_high AccStore
    walk_high written Hsingle Hhigh Hram_high) as Hwalk_high.
  destruct (scalar_exact_board_clint_translated_accepted_two_store_words
    cs priv tlb va second walk_low pa tlb_mid walk_high pa_high tlb' sys sys written source
    Hva Hactive Hplan Hlow Hwalk_low Hwidth Hwindow Haccept Hallow
    Hhigh Hwalk_high Hwindow_high Haccept_high Hallow_high) as (offset & _ & _ & Hsource & _).
  assert (Htrace : bus_trace = (walk_low ++ [txn]) ++ (walk_high ++ [txn_high])).
  { unfold bus_trace. rewrite <- app_assoc. reflexivity. }
  assert (Hroute : bus_txns_step bus bus_trace sys committed).
  { rewrite Htrace.
    eapply bus_txns_step_append; [exact Hroute_low|].
    eapply bus_txns_step_append; [exact Hwalk_high|].
    econstructor; [exact Hroute_high|constructor]. }
  assert (Hprojection : board_mmio_trace board bus_trace = [txn; txn_high]).
  { transitivity (board_mmio_trace board ((walk_low ++ [txn]) ++ (walk_high ++ [txn_high]))).
    - exact (f_equal (board_mmio_trace board) Htrace).
    - change (board_mmio_trace board (walk_low ++ [txn]) = [txn]) in Hprojection_low.
      change (board_mmio_trace board [txn_high] = [txn_high]) in Hprojection_high.
      transitivity (board_mmio_trace board (walk_low ++ [txn]) ++
        board_mmio_trace board (walk_high ++ [txn_high])).
      + apply board_mmio_trace_app.
      + change (board_mmio_trace board (walk_low ++ [txn]) ++
          board_mmio_trace board (walk_high ++ [txn_high]) = [txn] ++ [txn_high]).
        apply f_equal2; [exact Hprojection_low|].
        exact (eq_trans
          (scalar_exact_board_translated_data_mmio_suffix cs priv tlb_mid tlb' high_va pa_high
            AccStore walk_high [txn_high] (sys_ram sys) Hhigh Hram_high) Hprojection_high). }
  assert (Hfinal_hart : R_hart (set_tlb h tlb') final).
  { eapply R_hart_frame_clint; [exact Hhigh_hart|].
    intros q Htime Hcmp Hmsip. now apply Hwrite_frame. }
  assert (Hfinal_cache : R_scalar_direct_translation_cache tlb' final).
  { apply (scalar_direct_cache_lookup_frame tlb' high);
      [apply Hwrite_frame; discriminate|exact Hhigh_cache]. }
  assert (Hcommitted_sys : committed = BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
    (sys_clint committed) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)).
  { rewrite Hcommitted at 1. reflexivity. }
  exists translated, mid, high, final, committed, ttrans_low, ttrans_high, (tpriv ++ tpage ++ tlow ++ thigh).
  refine (conj Htranslate_low (conj Htranslate_high (conj Hptw_low (conj Hptw_high (conj Hrun _))))).
  split; [exact Hsource|]. split; [exact Hroute|].
  split; [exact Heffect|]. split; [exact Heffect_high|]. split; [exact Hprojection|].
  split; [exact Hfinal_hart|]. split; [exact Hfinal_cache|].
  split; [exact Hclint_final|]. split; [exact Hcommitted_sys|].
  intros r Htlb Hmsip Hcmp Htime. now rewrite Hwrite_frame, Hhigh_frame, Hframe.
Qed.
