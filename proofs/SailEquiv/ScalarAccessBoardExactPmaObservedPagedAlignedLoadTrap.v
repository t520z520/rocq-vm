(** * Close an observed paged aligned LOAD trap boundary *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv ClockBridge PCBridge FenceEquiv
  SeqMacroOutcome BoundaryOutcomeAgreement IrqEquivUpdateFull PrivEquiv_MretSretMacro
  ScalarAccessPointerMask ScalarMstatusModePreservation ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan Sv39EquivWalkRun
  ScalarAccessSourceGeometry ScalarAccessMisalignedRam ScalarAccessAlignedVirtualLoad ScalarAccessGeometry ScalarAccessLoadRawDecode ScalarAccessLoadTrapMacro MemComposition ScalarAccessVirtualRead
  ScalarAccessVirtualReadInversion ScalarAccessVirtualReadErrorInversion
  ScalarAccessBoardExactPmaLoadSetupInversion ScalarAccessBoardExactPmaLoadTranslationErrorReflect
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect ScalarAccessBoardExactPmaDataTranslationTrap
  ScalarAccessBoardAlignedLoadTranslationTrapFull
  ScalarAccessBoardExactPmaSingleFragmentRamLoadTranslationFaultRound
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessBoardCachePostlude
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaRamRange ScalarAccessSourceFetchReadPrefix
  ScalarAccessSourceReadRangesFullDeterminism ScalarAccessBoardExactPmaObservedSingletonLoadTranslationTrap
  ScalarAccessBoardExactPmaPagedLoadFragmentErrorReflect
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmaFaultRound
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmpFaultRound ScalarAccessAlignedRange
  ScalarAccessTranslatedAlignment ScalarAccessBoardExactPmaAlignedLoadPmpTrap.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_paged_aligned_load_trap_boundary_from_virtual `{FloatOps}
    sys h s step_no w (signed : bool) (imm : bv 12) (rs rd : reg_id) tlb ic
    fetch_txns fetched t_fetch waiting final final_mem trace fault_priv reported fault_pc executed t_virtual :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := encode_load w signed imm rs rd in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let width := width_bytes_Z w in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  (w = W8 -> signed = true) ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = true ->
  translation_active cs eff = true ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa width AccLoad false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (forall exc target, sail_exception_outcome reported = HTrap false (exception_code exc) target ->
    let code := exception_code exc in
    let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)) ->
  sail_run handle
    (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) width
      (ST.Load ST.Data) false false false)
    (entry, mem) (Values.Err (ST.Trap (fault_priv, reported, fault_pc))) executed t_virtual ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  exists exc target data_tlb data_txns translated context t_fragment,
    let htrap := apply_trap (set_icache (set_tlb h data_tlb) ic) false (exception_code exc) target in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) width
      (ST.Load ST.Data) ai false false false) (entry, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated)))
      executed t_fragment /\
    executed = (translated, mem) /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, width_bytes w)]
      data_txns (LoadFault exc target data_tlb) /\
    bus_txns_step bus data_txns ram ram /\
    sail_exception_outcome reported = HTrap false (exception_code exc) target /\
    waiting = false /\ final_mem = mem /\
    hart_tlb htrap = data_tlb /\ hart_icache htrap = ic /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (sail_exception_outcome reported) (fetch_txns ++ data_txns)) htrap ram /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (sail_exception_outcome reported) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.
Proof.
  intros irqs mtime rom ram mem cs priv eff va raw entry width ai Hwidth Hboundary Hwait Hnone Hfetch
    Hpaging Hsatp Hstatus Hlegal Hpmm Halign Hactive Hroute Hepc Hsd Htrap Hvirtual Hactual.
  assert (Hsingle : scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]).
  { apply scalar_virtual_ranges_aligned. exact Halign. }
  pose proof Hfetch as (_ & _ & _ & _ & Hfetched & Hcache & Hfetch_frame).
  assert (Hentry : R_hart (set_tlb h tlb) entry) by (apply R_hart_put_sail_nextpc; exact Hfetched).
  assert (Hentry_cache : R_scalar_direct_translation_cache tlb entry).
  { apply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hcache].
    unfold entry, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  pose proof (scalar_board_controls_through_translation s fetched entry Hfetch_frame
    ltac:(reflexivity)) as Hentry_frame.
  assert (Hcontrols : scalar_exact_board_sv39_controls 0x80000000 entry).
  { eapply scalar_exact_board_sv39_controls_frame;
      [|exact (scalar_exact_boundary_controls _ _ _ _ Hboundary)].
    intros r Hin. apply Hentry_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_frame Hpmm) as Hpmm_entry.
  destruct (scalar_exact_board_singleton_load_virtual_fault_fragment (set_tlb h tlb)
    entry rom ram rs imm w (ST.Trap (fault_priv, reported, fault_pc)) executed t_virtual
    Hentry Hpaging Hsatp Hstatus Hpmm_entry Hsingle Hvirtual)
    as (error & t_info & t_addr & t_pre & t_page & t_fragment & Hfragment & Hoff & _).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hlen : (1 <= width_bytes w <= 8)%nat) by (destruct w; cbn; lia).
  assert (Hwidth_Z : Z.of_nat (width_bytes w) = width) by (destruct w; reflexivity).
  assert (Hwidth_nat : Z.to_nat width = width_bytes w) by (destruct w; reflexivity).
  fold width in Hfragment.
  rewrite <- Hwidth_Z in Hfragment.
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  destruct (scalar_exact_board_paged_load_fragment_error_reflects 0x80000000
    (set_tlb h tlb) entry rom ram va (width_bytes w) [] ai error executed t_fragment
    Hsize Hlen Hentry Hentry_cache Hpaging Hsatp Hcontrols Hlegal eq_refl Hgva Hactive
    ltac:(rewrite Hwidth_Z; exact Hroute) Hfragment)
    as (data_txns & walk & exc & target & data_tlb & translated & context & t_translate & _ &
      Hload & Hdata & Hexecuted & _ & _ & Herr & Hraw & Hcause).
  rewrite Hwidth_Z in Hfragment.
  subst error.
  destruct (scalar_split_load_reported_trap
    (ST.register_lookup sail_priv_reg translated) context (sail_pc translated) va)
    as (canonical_reported & Hoffset & Hcanonical_label).
  assert (Hreported : canonical_reported = reported).
  { pose proof (eq_trans Hoff Hoffset) as Hsame. now inversion Hsame. }
  subst canonical_reported.
  assert (Hlabel : sail_exception_outcome reported = HTrap false (exception_code exc) target).
  { exact (eq_trans Hcanonical_label Hraw). }
  destruct (Htrap exc target Hlabel) as [Hmachine Hvec].
  pose proof Hfetch as (Hsource_fetch & Hfetch_bus & _).
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hfetch_bus) as Hsafe.
  set (htrap := apply_trap (set_icache (set_tlb h data_tlb) ic) false (exception_code exc) target).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram)).
  assert (Hreplay : exists kfinal ktrace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false (exception_code exc) target) (fetch_txns ++ data_txns)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false kfinal mem ktrace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false ktrace
      (HTrap false (exception_code exc) target) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap kfinal /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap kfinal).
  { destruct Hcause as [(Htranslate & -> & _ & Htxns) |
      (pa & -> & Htranslate & _ & _ & Hprotection)].
    - subst data_txns.
      assert (Htarget : target = va).
      { assert (Hfault : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
          [(va, width_bytes w)] walk (LoadFault exc va tlb)).
        { now apply ScalarReadRangesTranslationFault. }
        destruct (scalar_direct_read_ranges_ram_outcome_deterministic _ _ ram cfg cs priv [] tlb
          [(va, width_bytes w)] walk walk _ _ Hload Hfault Hdata Hdata) as (_ & Hsame).
        now inversion Hsame. }
      subst target.
      assert (Hkind : exists page : bool, exc = if page then ExcLoadPageFault else ExcLoadAccessFault).
      { destruct (scalar_direct_translation_fault_kind cfg cs tlb priv AccLoad va walk exc Htranslate)
          as [-> | ->]; [now exists true|now exists false]. }
      destruct Hkind as (page & ->).
      exact (scalar_exact_board_aligned_load_translation_trap_from_fetch sys h s step_no w signed imm rs rd
        tlb ic fetch_txns walk page fetched t_fetch Hwidth Hboundary Hwait Hnone Hsafe Hfetch Hpaging
        Hsatp Hstatus Hlegal Hpmm Halign Htranslate Hdata Hepc Hsd Hmachine Hvec).
    - assert (Hdenial : target = va /\ data_txns = walk /\ bus_txns_step bus walk ram ram /\
        (pmp_check (csr_pmp cs) eff pa w AccLoad = false \/
         pma_check_access cfg pa w AccLoad false false = None)).
      { destruct Hprotection as [(Hpma & -> & ->) | (fault & reads & Hdenied & -> & -> & Hrange)].
        - split; [reflexivity|]. split; [reflexivity|]. split; [exact Hdata|].
          right. unfold pma_check_access. exact Hpma.
        - assert (Hpa_align : is_aligned pa w = true).
          { exact (translate_addr_direct_success_preserves_alignment _ _ _ _ _ _ _ _ _ _
              Htranslate Halign). }
          pose proof (ScalarAccessAlignedRange.scalar_aligned_checks_are_single
            cs eff AccLoad pa w pma_ram_attrs Hpa_align) as Hchecks.
          change (scalar_first_denied
            (scalar_physical_checks cs eff AccLoad pa (width_bytes w) pma_ram_attrs) = Some fault)
            in Hdenied.
          assert (Hpmp : pmp_check (csr_pmp cs) eff pa w AccLoad = false /\ fault = pa).
          { rewrite Hchecks in Hdenied. destruct (pmp_check (csr_pmp cs) eff pa w AccLoad);
              cbn [scalar_first_denied] in Hdenied; [discriminate|].
            injection Hdenied as <-. now split. }
          destruct Hpmp as (Hpmp & ->).
          assert (Htarget : scalar_fault_address va pa pa = va).
          { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
          pose proof (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htranslate) as Hloads.
          destruct (scalar_ram_read_prefix _ _ walk reads ram ram Hloads Hdata) as (Hwalk & _).
          pose proof (proj1 (scalar_exact_board_ram_range_permissions 0x80000000 entry pa (width_bytes w)
            false Hsize Hlen Hrange (scalar_exact_board_sv39_pma _ _ Hcontrols))) as Hpma.
          assert (Hcanonical : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
            [(va, width_bytes w)] walk (LoadFault ExcLoadAccessFault (scalar_fault_address va pa pa) data_tlb)).
          { rewrite <- (app_nil_r walk).
            eapply ScalarReadRangesAccessFault with (attrs := pma_ram_attrs) (fault := pa).
            - exact Htranslate.
            - exact Hpma.
            - now left.
            - change (scalar_read_chunks []
                (scalar_physical_checks cs eff AccLoad pa (width_bytes w) pma_ram_attrs)
                [] (inr pa)).
              rewrite Hchecks, Hpmp. constructor. }
          destruct (scalar_direct_read_ranges_ram_outcome_deterministic _ _ ram cfg cs priv [] tlb
            [(va, width_bytes w)] (walk ++ reads) walk _ _ Hload Hcanonical Hdata Hwalk) as (Hsame & _).
          exact (conj Htarget (conj Hsame (conj Hwalk (or_introl Hpmp)))). }
      destruct Hdenial as (-> & -> & Hwalk & Hdeny).
      exact (scalar_exact_board_aligned_load_protection_trap_from_fetch sys h s step_no w signed imm rs rd
        tlb ic pa data_tlb fetch_txns walk fetched t_fetch Hwidth Hboundary Hwait Hnone Hsafe Hfetch
        Hpaging Hsatp Hstatus Hlegal Hpmm Halign Htranslate Hwalk Hdeny Hepc Hsd Hmachine Hvec). }
  destruct Hreplay as (kfinal & ktrace & Hsource & Hrun & Hobserve & Hclock & Hboundary').
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (Hwaiting & Hend & Hmem & Htrace).
  subst kfinal ktrace.
  assert (Hcache_frame : hart_tlb htrap = data_tlb /\ hart_icache htrap = ic).
  { unfold htrap, apply_trap, take_trap. cbn beta zeta.
    destruct (negb _ && _)%bool; split; reflexivity. }
  exists exc, target, data_tlb, data_txns, translated, context, t_fragment.
  split; [exact Hfragment|]. split; [exact Hexecuted|]. split; [exact Hload|]. split; [exact Hdata|].
  split; [exact Hlabel|]. split; [exact Hwaiting|]. split; [exact Hmem|].
  destruct Hcache_frame as [Htlb Hic]. split; [exact Htlb|]. split; [exact Hic|].
  rewrite Hlabel, Hwaiting.
  exact (conj Hsource (conj Hobserve (conj Hclock Hboundary'))).
Qed.
