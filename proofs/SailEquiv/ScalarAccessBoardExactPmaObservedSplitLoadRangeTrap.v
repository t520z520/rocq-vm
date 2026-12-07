(** * Close the observed exact split LOAD range-trap boundary *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv ClockBridge PCBridge FenceEquiv
  SeqMacroOutcome BoundaryOutcomeAgreement IrqEquivUpdateFull PrivEquiv_MretSretMacro
  ScalarAccessPointerMask ScalarMstatusModePreservation ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan Sv39EquivWalkRun
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect ScalarAccessBoardExactPmaRamRange
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowFaultRound ScalarAccessBoardExactPmaTwoFragmentRamLoadFaultReplay
  ScalarAccessSourceTranslationDeterminism ScalarAccessSourceFetchReadPrefix
  ScalarAccessServedSingleReadRange ScalarAccessServedReadChunkRange ScalarAccessLoadTrapMacro
  ScalarAccessBoardControls ScalarAccessBoardCachePostlude ScalarAccessBoardTranslationProfile
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule MemComposition RamChunks.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedSplitLoadTranslationTrap
  ScalarAccessBoardExactPmaSplitLoadRangeFaultReflect ScalarAccessSourceReadRangesFullDeterminism
  ScalarAccessLoadRawDecode ScalarAccessVirtualRamReadSplit ScalarAccessSourceGeometry ScalarAccessMisalignedRam ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmaFaultRound
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmpFaultRound
  ScalarAccessBoardExactPmaTwoFragmentRamLoadHighPmaFaultRound
  ScalarAccessBoardExactPmaTwoFragmentRamLoadHighPmpFaultRound
  ScalarAccessBoardExactPmaEncodedLoadTrapControls ScalarAccessOrdinaryTrapHandler.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_split_load_range_trap_boundary_from_virtual_with_controls `{FloatOps}
    sys h s step_no w (signed : bool) (imm : bv 12) (rs rd : reg_id) tlb ic first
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
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let lo := Z.to_nat first in
  let hi := Z.to_nat second in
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
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (forall exc fva, sail_exception_outcome reported = HTrap false (exception_code exc) fva ->
    let code := exception_code exc in
    let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)) ->
  (forall pa data low_end low_trace,
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
      (ST.Load ST.Data) ai false false false)
      (entry, mem) (Values.Ok (ST.Physaddr pa, data)) low_end low_trace ->
    0x80000000 <= bv_unsigned pa) ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa first AccLoad false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa lo = true) ->
  (forall pa_low mid_tlb walk_low reads_low,
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) ->
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, lo)]
      (walk_low ++ reads_low) (LoadOk (mem_read_bytes ram pa_low lo) mid_tlb) ->
    bus_txns_step bus (walk_low ++ reads_low) ram ram ->
    forall pa walk tlb',
    translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa second AccLoad false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa hi = true) ->
  sail_run handle
    (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) width
      (ST.Load ST.Data) false false false)
    (entry, mem) (Values.Err (ST.Trap (fault_priv, reported, fault_pc))) executed t_virtual ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  exists exc target data_tlb data_txns translated context error t_info t_addr t_read,
    executed = (translated, mem) /\
    sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (entry, mem) (Values.Err error) executed t_read /\
    t_virtual = t_info ++ t_addr ++ t_read /\
    error = ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated) /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, lo); (va_high, hi)]
      data_txns (LoadFault exc target data_tlb) /\
    bus_txns_step bus data_txns ram ram /\
    scalar_exact_board_split_load_trap_replay sys h s step_no data_tlb ic exc target
      fetch_txns data_txns reported waiting final final_mem trace /\
    scalar_board_controls_preserved s final.
Proof.
  intros irqs mtime rom ram mem cs priv eff va raw entry width second va_high lo hi ai Hwidth
    Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hbounds Hsplit Hactive
    Hepc Hsd Htrap Hallow_low Hroute_low Hroute_high Hvirtual Hactual.
  pose proof Hfetch as (Hsource_fetch & Hfetch_bus & _ & _ & Hfetched & Hcache & Hfetch_frame).
  assert (Hentry : R_hart (set_tlb h tlb) entry) by (apply R_hart_put_sail_nextpc; exact Hfetched).
  assert (Hentry_cache : R_scalar_direct_translation_cache tlb entry).
  { apply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hcache].
    unfold entry, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  pose proof (scalar_board_controls_through_translation s fetched entry Hfetch_frame
    ltac:(reflexivity)) as Hentry_frame.
  pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hstart_controls.
  assert (Hcontrols : scalar_exact_board_sv39_controls 0x80000000 entry).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hstart_controls].
    intros r Hin. apply Hentry_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_frame Hpmm) as Hpmm_entry.
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hfetch_bus) as Hsafe.
  destruct (scalar_exact_board_split_load_virtual_translation_fault_reflects (set_tlb h tlb)
    entry rom ram rs imm w first (ST.Trap (fault_priv, reported, fault_pc)) executed t_virtual
    Hbounds Hsplit Hactive Hentry Hentry_cache Hpaging Hsatp Hcontrols Hlegal Hstatus
    Hpmm_entry Hallow_low Hvirtual)
    as (error & t_info & t_addr & t_read & Hinfo & Haddr & Hread & Hoff & Htrace & Hobs).
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  destruct (scalar_exact_board_split_load_range_fault_reflects_with_body_frame (set_tlb h tlb)
    entry rom ram va w ai first error executed t_read Hbounds Hsplit Hactive Hentry Hentry_cache
    Hpaging Hsatp Hcontrols Hlegal eq_refl Hgva Hallow_low Hroute_low Hroute_high Hread)
    as (exc & target & data_tlb & data_txns & translated & context & tpre & tpaging &
      Hexecuted & Hbody & _ & Herr & Hraw_label & Hload & Hdata & Hphase & Hbody_frame & Hbody_context).
  pose proof (ScalarAccessBoardExactPmaObservedSplitLoadTranslationTrap.scalar_split_load_fault_reported_label
    va target exc error (ST.register_lookup sail_priv_reg translated) context (sail_pc translated)
    fault_priv reported fault_pc Herr Hraw_label Hoff) as Hlabel.
  destruct (Htrap exc target Hlabel) as [Hmachine Hvec].
  assert (Hlo_nat : Z.of_nat lo = first) by (unfold lo; apply Z2Nat.id; lia).
  assert (Hhi_nat : Z.of_nat hi = second) by (unfold hi; apply Z2Nat.id; unfold second; lia).
  assert (Hwidth8 : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hlo : (1 <= lo <= 8)%nat) by (split; apply Nat2Z.inj_le; rewrite Hlo_nat; lia).
  assert (Hplan : scalar_virtual_ranges (translation_active cs eff) va w = [(va, lo); (va_high, hi)]).
  { destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hresolved).
    fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
    assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
    rewrite Hsecond in Hresolved. rewrite Hactive. exact Hresolved. }
  assert (Hodd : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w (translation_active cs eff) Halign) in Hplan.
    discriminate Hplan. }
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  assert (Hsource_load : load_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb
      va w data_txns (LoadFault exc target data_tlb)).
  { rewrite Hempty.
    apply (proj2 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
      tlb va w data_txns (LoadFault exc target data_tlb) eq_refl Hodd)).
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) data_txns
      (LoadFault exc target data_tlb)).
    now rewrite Hplan. }
  assert (Hbus : bus_txns_step bus (fetch_txns ++ data_txns) ram ram).
  { exact (bus_txns_step_append bus fetch_txns data_txns ram ram ram Hfetch_bus Hdata). }
  unfold raw in Hsource_fetch. rewrite vm_decode_load in Hsource_fetch by exact Hwidth.
  pose proof (scalar_source_load_fault_macro cfg translate_addr_direct irqs mtime h ram ram bus
    w imm signed rs rd raw tlb ic data_tlb fetch_txns data_txns exc target
    Hempty Hwait Hnone Hsource_fetch Hsource_load Hbus) as Hsource.
  set (htrap := apply_trap (set_icache (set_tlb h data_tlb) ic) false (exception_code exc) target).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram)).
  assert (Hreplay : exists kfinal ktrace,
    sail_macro_step handle step_no false (fun _ => true) s mem false kfinal mem ktrace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false ktrace
      (HTrap false (exception_code exc) target) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap kfinal /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap kfinal).
  { destruct Hphase as [(tlow & walk & Hkind & _ & _) |
      (pa_low & low & mid_regs & mid_tlb & walk_low & reads_low & walk_high & reads_high & tlow & thigh &
        Htrans_low & Hbus_low & Hbus_high & Hkind & _ & Htxns & _ & _ & Hload_low & Hload_high)].
    - unfold scalar_exact_board_load_fragment_route in Hkind.
      destruct Hkind as [(Htrans & -> & Htxns) |
        (pa & -> & Htrans & [(Hpma & -> & Htxns) | (fault & reads & Hdenied & -> & Htxns & Hrange)])].
      + subst data_txns.
        assert (Hcanonical : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
          [(va, lo); (va_high, hi)] walk (LoadFault exc va tlb)).
        { now apply ScalarReadRangesTranslationFault. }
        destruct (scalar_direct_read_ranges_ram_outcome_deterministic _ _ ram cfg cs priv [] tlb
          [(va, lo); (va_high, hi)] walk walk _ _ Hload Hcanonical Hdata Hdata) as (_ & Hsame).
        assert (Htarget : target = va) by now inversion Hsame.
        subst target.
        destruct (scalar_exact_board_two_fragment_load_low_fault_from_fetch
          sys h s step_no w signed imm rs rd tlb ic first exc fetch_txns walk fetched t_fetch
          Hwidth Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm
          Hbounds Hsplit Hactive Htrans Hdata Hepc Hsd Hmachine Hvec)
          as (kfinal & ktrace & _ & _ & Hrun & Hobserve & Hclock & Hboundary').
        now exists kfinal, ktrace.
      + subst data_txns.
        change (pma_check_range cfg pa (Z.of_nat lo) AccLoad false false = None) in Hpma.
        rewrite Hlo_nat in Hpma.
        destruct (scalar_exact_board_paged_load_pma_fault_from_fetch
          sys h s step_no w signed imm rs rd tlb ic pa data_tlb first fetch_txns walk fetched t_fetch
          Hwidth Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm
          (or_introl (conj Hbounds Hsplit)) Hactive Htrans Hpma Hdata Hepc Hsd Hmachine Hvec)
          as (kfinal & ktrace & _ & _ & Hrun & Hobserve & Hclock & Hboundary').
        now exists kfinal, ktrace.
      + subst data_txns.
        pose proof (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans) as Hloads.
        destruct (scalar_ram_read_prefix _ _ walk reads ram ram Hloads Hdata) as (Hwalk & _).
        destruct (scalar_exact_board_paged_load_pmp_fault_from_fetch
          sys h s step_no w signed imm rs rd tlb ic pa fault data_tlb first fetch_txns walk fetched t_fetch
          Hwidth Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm
          (or_introl (conj Hbounds Hsplit)) Hactive Htrans Hrange Hdenied Hwalk Hepc Hsd Hmachine Hvec)
          as (r & n & kfinal & ktrace & _ & _ & _ & _ & Hrun & Hobserve & Hclock & Hboundary').
        now exists kfinal, ktrace.
    - destruct (ScalarAccessBoardExactPmaObservedSplitLoadTranslationTrap.scalar_exact_board_split_load_low_permissions
        cs priv tlb va pa_low mid_tlb lo walk_low reads_low s ram Hlo
        (scalar_exact_board_sv39_pma _ _ Hstart_controls) Htrans_low Hload_low Hbus_low)
        as (Hwalk_low & Hallowed_low & Hrange_low).
      unfold scalar_exact_board_load_fragment_route in Hkind.
      destruct Hkind as [(Htrans & -> & Hserved) |
        (pa & -> & Htrans & [(Hpma & -> & Hserved) | (fault & reads & Hdenied & -> & Hserved & Hrange)])].
      + subst reads_high.
        assert (Hcanonical : scalar_read_ranges translate_addr_direct cfg cs priv [] mid_tlb
          [(va_high, hi)] walk_high (LoadFault exc va_high mid_tlb)).
        { now apply ScalarReadRangesTranslationFault. }
        destruct (scalar_direct_read_ranges_ram_outcome_deterministic _ _ ram cfg cs priv [] mid_tlb
          [(va_high, hi)] walk_high walk_high _ _ Hload_high Hcanonical Hbus_high Hbus_high) as (_ & Hsame).
        assert (Htarget : target = va_high) by now inversion Hsame.
        subst target.
        destruct (scalar_exact_board_two_fragment_load_high_fault_from_fetch
          sys h s step_no w signed imm rs rd tlb ic pa_low mid_tlb first exc fetch_txns walk_low walk_high
          fetched t_fetch Hwidth Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm
          Hbounds Hsplit Hactive Htrans_low Htrans Hwalk_low Hbus_high Hallowed_low Hrange_low
          Hepc Hsd Hmachine Hvec)
          as (_ & kfinal & ktrace & _ & _ & Hrun & Hobserve & Hclock & Hboundary').
        now exists kfinal, ktrace.
      + subst reads_high.
        change (pma_check_range cfg pa (Z.of_nat hi) AccLoad false false = None) in Hpma.
        rewrite Hhi_nat in Hpma.
        destruct (scalar_exact_board_two_fragment_load_high_pma_fault_from_fetch
          sys h s step_no w signed imm rs rd tlb ic pa_low mid_tlb pa data_tlb first fetch_txns walk_low
          walk_high fetched t_fetch Hwidth Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal
          Hpmm Hbounds Hsplit Hactive Htrans_low Htrans Hpma Hwalk_low Hbus_high Hallowed_low Hrange_low
          Hepc Hsd Hmachine Hvec)
          as (_ & kfinal & ktrace & _ & _ & Hrun & Hobserve & Hclock & Hboundary').
        now exists kfinal, ktrace.
      + subst reads_high.
        pose proof (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans) as Hloads.
        destruct (scalar_ram_read_prefix _ _ walk_high reads ram ram Hloads Hbus_high) as (Hwalk_high & _).
        destruct (scalar_exact_board_two_fragment_load_high_pmp_fault_from_fetch
          sys h s step_no w signed imm rs rd tlb ic pa_low mid_tlb pa fault data_tlb first fetch_txns
          walk_low walk_high fetched t_fetch Hwidth Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp
          Hstatus Hlegal Hpmm Hbounds Hsplit Hactive Htrans_low Htrans Hrange Hdenied Hwalk_low
          Hwalk_high Hallowed_low Hrange_low Hepc Hsd Hmachine Hvec)
          as (_ & _ & _ & kfinal & ktrace & _ & _ & _ & _ & Hrun & Hobserve & Hclock & Hboundary').
        now exists kfinal, ktrace. }
  destruct Hreplay as (kfinal & ktrace & Hrun & Hobserve & Hclock & Hboundary').
  exists exc, target, data_tlb, data_txns, translated, context, error, t_info, t_addr, t_read.
  split; [exact Hexecuted|]. split; [exact Hread|]. split; [exact Htrace|].
  split; [exact Herr|]. split; [exact Hload|]. split; [exact Hdata|].
  pose proof (ScalarAccessBoardExactPmaObservedSplitLoadTranslationTrap.scalar_exact_board_split_load_trap_replay_from_runs
    sys h s step_no data_tlb ic exc target fetch_txns data_txns reported waiting final final_mem trace
    kfinal ktrace Hlabel Hsource Hactual Hrun Hobserve Hclock Hboundary') as Hpaired.
  split; [exact Hpaired|].
  pose proof Hpaired as (_ & _ & _ & _ & _ & _ & _ & Hactual_observed & _).
  rewrite Hlabel in Hactual_observed.
  destruct Hbody_context as (exception & Hkind & Hcontext).
  rewrite Herr in Hoff.
  assert (Hfault_regs : fault_priv = ST.register_lookup sail_priv_reg translated /\
    fault_pc = sail_pc translated).
  { destruct (scalar_split_load_reported_trap (ST.register_lookup sail_priv_reg translated)
      context (sail_pc translated) va) as (canonical_reported & Hoffset & _).
    pose proof (eq_trans Hoff Hoffset) as Hsame. now inversion Hsame. }
  destruct Hfault_regs as (Hfault_priv & Hfault_pc).
  rewrite Hfault_priv, Hfault_pc, Hcontext in Hoff.
  rewrite Hfault_priv, Hfault_pc, Hexecuted in Hvirtual.
  exact (scalar_exact_board_encoded_load_trap_controls_from_body sys h s step_no w signed imm rs rd
    tlb ic fetch_txns fetched t_fetch data_tlb translated exc exception target reported
    t_virtual waiting final final_mem trace Hboundary Hwait Hwidth Hfetch Hpaging Hsatp Hstatus Hpmm
    Hkind Hbody Hbody_frame Hepc Hsd Hmachine Hvec Hoff Hvirtual Hactual Hactual_observed).
Qed.

Theorem scalar_exact_board_split_load_range_trap_boundary_from_virtual `{FloatOps}
    sys h s step_no w (signed : bool) (imm : bv 12) (rs rd : reg_id) tlb ic first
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
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let lo := Z.to_nat first in
  let hi := Z.to_nat second in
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
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (forall exc fva, sail_exception_outcome reported = HTrap false (exception_code exc) fva ->
    let code := exception_code exc in
    let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)) ->
  (forall pa data low_end low_trace,
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
      (ST.Load ST.Data) ai false false false)
      (entry, mem) (Values.Ok (ST.Physaddr pa, data)) low_end low_trace ->
    0x80000000 <= bv_unsigned pa) ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa first AccLoad false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa lo = true) ->
  (forall pa_low mid_tlb walk_low reads_low,
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) ->
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, lo)]
      (walk_low ++ reads_low) (LoadOk (mem_read_bytes ram pa_low lo) mid_tlb) ->
    bus_txns_step bus (walk_low ++ reads_low) ram ram ->
    forall pa walk tlb',
    translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa second AccLoad false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa hi = true) ->
  sail_run handle
    (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) width
      (ST.Load ST.Data) false false false)
    (entry, mem) (Values.Err (ST.Trap (fault_priv, reported, fault_pc))) executed t_virtual ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  exists exc target data_tlb data_txns translated context error t_info t_addr t_read,
    executed = (translated, mem) /\
    sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (entry, mem) (Values.Err error) executed t_read /\
    t_virtual = t_info ++ t_addr ++ t_read /\
    error = ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated) /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, lo); (va_high, hi)]
      data_txns (LoadFault exc target data_tlb) /\
    bus_txns_step bus data_txns ram ram /\
    scalar_exact_board_split_load_trap_replay sys h s step_no data_tlb ic exc target
      fetch_txns data_txns reported waiting final final_mem trace.
Proof.
  intros irqs mtime rom ram mem cs priv eff va raw entry width second va_high lo hi ai Hwidth
    Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hbounds Hsplit Hactive
    Hepc Hsd Htrap Hallow_low Hroute_low Hroute_high Hvirtual Hactual.
  destruct (scalar_exact_board_split_load_range_trap_boundary_from_virtual_with_controls
    sys h s step_no w signed imm rs rd tlb ic first fetch_txns fetched t_fetch waiting final final_mem trace
    fault_priv reported fault_pc executed t_virtual Hwidth Hboundary Hwait Hnone Hfetch Hpaging
    Hsatp Hstatus Hlegal Hpmm Hbounds Hsplit Hactive Hepc Hsd Htrap Hallow_low Hroute_low
    Hroute_high Hvirtual Hactual)
    as (exc & target & data_tlb & data_txns & translated & context & error & t_info & t_addr & t_read &
      Hexecuted & Hread & Htrace & Herr & Hload & Hdata & Hreplay & _).
  exists exc, target, data_tlb, data_txns, translated, context, error, t_info, t_addr, t_read.
  exact (conj Hexecuted (conj Hread (conj Htrace (conj Herr (conj Hload (conj Hdata Hreplay)))))).
Qed.
