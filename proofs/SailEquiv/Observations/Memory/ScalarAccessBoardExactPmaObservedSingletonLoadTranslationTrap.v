(** * Close the observed exact singleton LOAD translation-trap boundary *)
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
  ScalarAccessSourceGeometry MemComposition ScalarAccessVirtualRead
  ScalarAccessVirtualReadInversion ScalarAccessVirtualReadErrorInversion
  ScalarAccessBoardExactPmaLoadSetupInversion ScalarAccessBoardExactPmaLoadTranslationErrorReflect
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect ScalarAccessBoardExactPmaDataTranslationTrap
  ScalarAccessBoardAlignedLoadTranslationTrapFull
  ScalarAccessBoardExactPmaSingleFragmentRamLoadTranslationFaultRound
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessBoardCachePostlude
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_singleton_load_virtual_fault_fragment
    h s rom ram rs (imm : mword 12) w outcome final trace :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  R_hart h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  sail_run handle
    (Sail.vmem_read (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) false false false)
    (s, mem) (Values.Err outcome) final trace ->
  exists error t_info t_addr t_pre t_page t_fragment,
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) (width_bytes_Z w)
      (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err error) final t_fragment /\
    outcome = Sail.with_excinst_offset error (ST.Virtaddr va) /\
    trace = t_info ++ t_addr ++ (t_pre ++ t_page ++ t_fragment).
Proof.
  intros cs eff va mem ai Hhart Hpaging Hsatp Hstatus Hpmm Hranges Hrun.
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram']. reflexivity. }
  destruct (sail_vmem_read_error_inversion handle Hno_extra _ _ _ _ _ _ _ Hrun)
    as (actual_info & configured & t_info & Hinfo &
      [(address_error & t_addr & Haddr & _)
      | (actual_va & addressed & read_error & t_addr & t_read & Haddr & Hread & Houtcome & Htrace)]).
  - destruct (sail_exact_board_load_setup_inversion 0x80000000 h s mem w rs imm
      actual_info (ST.Ext_DataAddr_Error address_error) configured final t_info t_addr
      Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr) as (_ & _ & Himpossible & _).
    discriminate Himpossible.
  - destruct (sail_exact_board_load_setup_inversion 0x80000000 h s mem w rs imm
      actual_info (ST.Ext_DataAddr_OK actual_va) configured addressed t_info t_addr
      Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr)
      as (Hai & Hconfigured & Haddress & Haddressed & t_page & Hpage).
    injection Haddress as Haddress. subst actual_info actual_va configured addressed.
    set (paged := translation_active cs eff).
    fold paged in Hranges.
    destruct (sail_scalar_virtual_ranges_agree va paged w) as (first & second & Hsplit & Hplan).
    assert (Hsingle : (paged && (second >? 0))%bool = false).
    { rewrite Z.gtb_ltb. rewrite Hranges in Hplan.
      destruct (paged && (0 <? second)); [discriminate Hplan|reflexivity]. }
    set (reg := ST.R_Privilege ST.cur_privilege).
    set (current := ST.register_lookup reg s).
    assert (Hpre : exists t_pre, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) t_pre).
    { eexists. econstructor; [reflexivity|constructor]. }
    destruct Hpre as [t_pre Hpre].
    assert (Hbefore : Sail.match_memory_trigger_before current
      (ST.TriggerAddress (ST.TriggerAddress_Load, va, width_bytes_Z w))
      (Sail.access_is_gva ai) = ST.returnM None)
      by (apply MemComposition.memory_trigger_before_disabled).
    destruct (sail_vmem_read_addr_single_fragment_inversion
      board (ST.Virtaddr va) w ai (Values.Err read_error) (s, mem) final
      current paged first second t_pre t_page t_read Hpre Hbefore eq_refl Hsplit Hsingle Hpage
      ltac:(intros; apply MemComposition.memory_trigger_after_disabled) Hread)
      as (read_value & t_fragment & Hfragment & Hresult).
    destruct read_value as [[pa bytes]|fault]; [discriminate|].
    injection Hresult as Hresult. subst fault.
    pose proof (sail_vmem_read_addr_single_fragment_fault handle Hno_extra (ST.Virtaddr va) w ai
      (s, mem) final current paged first second read_error t_pre t_page t_fragment
      Hpre Hbefore eq_refl Hsplit Hsingle Hpage Hfragment) as Hcanonical.
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hread Hcanonical) as (_ & _ & Hpieces).
    exists read_error, t_info, t_addr, t_pre, t_page, t_fragment.
    split; [exact Hfragment|]. split; [exact Houtcome|].
    now rewrite Htrace, Hpieces.
Qed.

Theorem scalar_exact_board_singleton_load_translation_trap_boundary_from_virtual `{FloatOps}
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
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (forall exc, sail_exception_outcome reported = HTrap false (exception_code exc) va ->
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
  (exists original exc walk t_fragment t_translate t_trap,
    let htrap := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code exc) va in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    let inner := ST.Trap (ST.register_lookup sail_priv_reg entry, original, sail_pc entry) in
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) width
      (ST.Load ST.Data) ai false false false) (entry, mem) (Values.Err inner) executed t_fragment /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (ST.AccessInfo_eff_privilege ai))
      (entry, mem) (Values.Err (original, tt)) (entry, mem) t_translate /\
    sail_run handle (Sail.trap original) (entry, mem) inner (entry, mem) t_trap /\
    t_fragment = t_translate ++ t_trap /\
    Sail.with_excinst_offset inner (ST.Virtaddr va) = ST.Trap (fault_priv, reported, fault_pc) /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransFault exc) /\
    bus_txns_step bus walk ram ram /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) t_translate = walk /\
    sail_exception_outcome reported = HTrap false (exception_code exc) va /\
    executed = (entry, mem) /\ waiting = false /\ final_mem = mem /\
    hart_tlb htrap = tlb /\ hart_icache htrap = ic /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (sail_exception_outcome reported) (fetch_txns ++ walk)) htrap ram /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (sail_exception_outcome reported) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final) \/
  (exists error t_fragment,
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) width
      (ST.Load ST.Data) ai false false false) (entry, mem) (Values.Err error) executed t_fragment /\
    ST.Trap (fault_priv, reported, fault_pc) = Sail.with_excinst_offset error (ST.Virtaddr va) /\
    scalar_load_fragment_physical_error va width ai (entry, mem) error executed t_fragment).
Proof.
  intros irqs mtime rom ram mem cs priv eff va raw entry width ai Hwidth Hboundary Hwait Hnone Hfetch
    Hpaging Hsatp Hstatus Hlegal Hpmm Hranges Hepc Hsd Htrap Hvirtual Hactual.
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
    Hentry Hpaging Hsatp Hstatus Hpmm_entry Hranges Hvirtual)
    as (error & t_info & t_addr & t_pre & t_page & t_fragment & Hfragment & Hoff & _).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  destruct (scalar_exact_board_load_fragment_error_reflects_translation 0x80000000
    (set_tlb h tlb) entry rom ram va (width_bytes w) ai error executed t_fragment
    Hsize Hentry Hentry_cache Hpaging Hsatp Hcontrols Hlegal eq_refl Hfragment)
    as [(original & exc & walk & t_translate & t_trap & Htranslated & Htrap_run &
      Hpiece_trace & Hexecuted & Herr & Hraw_label & Htranslate & Hwalk & Hproject & _)
      | Hphysical].
  - left.
    subst error.
    destruct (scalar_split_load_reported_trap
      (ST.register_lookup sail_priv_reg entry) original (sail_pc entry) va)
      as (canonical_reported & Hoffset & Hcanonical_label).
    change (ST.Trap (fault_priv, reported, fault_pc) =
      Sail.with_excinst_offset
        (ST.Trap (ST.register_lookup sail_priv_reg entry, original, sail_pc entry))
        (ST.Virtaddr va)) in Hoff.
    assert (Hreported : canonical_reported = reported).
    { pose proof (eq_trans Hoff Hoffset) as Hsame. now inversion Hsame. }
    subst canonical_reported.
    assert (Hlabel : sail_exception_outcome reported = HTrap false (exception_code exc) va).
    { exact (eq_trans Hcanonical_label Hraw_label). }
    pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _
      (proj1 Hfetch) (proj1 (proj2 Hfetch))) as Hsafe.
    destruct (Htrap exc Hlabel) as [Hmachine Hvec].
    set (htrap := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code exc) va).
    set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram)).
    assert (Hreplay : exists kfinal ktrace,
      hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
        (mkHartMacroObservation (HTrap false (exception_code exc) va) (fetch_txns ++ walk)) htrap ram /\
      sail_macro_step handle step_no false (fun _ => true) s mem false kfinal mem ktrace /\
      sail_macro_observes_hart_outcome handle step_no false s mem false ktrace
        (HTrap false (exception_code exc) va) /\
      scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap kfinal /\
      R_scalar_exact_board_boundary 0x80000000 sys_final htrap kfinal).
    { destruct (is_aligned va w) eqn:Halign.
      - assert (Hkind : exists page : bool, exc = if page then ExcLoadPageFault else ExcLoadAccessFault).
        { destruct (scalar_direct_translation_fault_kind cfg cs tlb priv AccLoad va walk exc Htranslate)
            as [-> | ->]; [now exists true|now exists false]. }
        destruct Hkind as (page & ->).
        exact (scalar_exact_board_aligned_load_translation_trap_from_fetch
          sys h s step_no w signed imm rs rd tlb ic fetch_txns walk page fetched t_fetch
          Hwidth Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm
          Halign Htranslate Hwalk Hepc Hsd Hmachine Hvec).
      - assert (Hactive : translation_active cs eff = true) by (inversion Htranslate; assumption).
        destruct (scalar_exact_board_single_fragment_load_translation_fault_from_fetch
          sys h s step_no w signed imm rs rd tlb ic exc fetch_txns walk fetched t_fetch
          Hwidth Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm
          Halign Hranges Hactive Htranslate Hwalk Hepc Hsd Hmachine Hvec)
          as (kfinal & ktrace & _ & Hpaired).
        now exists kfinal, ktrace. }
    destruct Hreplay as (kfinal & ktrace & Hsource & Hrun & Hobserve & Hclock & Hboundary').
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
      as (Hwaiting & Hend & Hmem & Htrace).
    subst kfinal ktrace.
    assert (Hcache_frame : hart_tlb htrap = tlb /\ hart_icache htrap = ic).
    { unfold htrap, apply_trap, take_trap. cbn beta zeta.
      destruct (negb _ && _)%bool; split; reflexivity. }
    exists original, exc, walk, t_fragment, t_translate, t_trap.
    split; [exact Hfragment|]. split; [exact Htranslated|]. split; [exact Htrap_run|].
    split; [exact Hpiece_trace|]. split; [symmetry; exact Hoff|].
    split; [exact Htranslate|]. split; [exact Hwalk|]. split; [exact Hproject|].
    split; [exact Hlabel|]. split; [exact Hexecuted|].
    split; [exact Hwaiting|]. split; [exact Hmem|].
    destruct Hcache_frame as [Htlb Hic].
    split; [exact Htlb|]. split; [exact Hic|].
    rewrite Hlabel, Hwaiting.
    exact (conj Hsource (conj Hobserve (conj Hclock Hboundary'))).
  - right. exists error, t_fragment. exact (conj Hfragment (conj Hoff Hphysical)).
Qed.
