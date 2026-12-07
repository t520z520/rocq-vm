(** * Close the observed exact split LOAD translation-trap boundary *)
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

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Local Lemma scalar_exact_board_split_load_low_permissions
    cs priv tlb va pa mid_tlb lo walk reads s ram :
  (1 <= lo <= 8)%nat ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa mid_tlb) ->
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, lo)]
    (walk ++ reads) (LoadOk (mem_read_bytes ram pa lo) mid_tlb) ->
  bus_txns_step bus (walk ++ reads) ram ram ->
  bus_txns_step bus walk ram ram /\
  scalar_first_denied
    (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa lo pma_ram_attrs) = None /\
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa lo = true.
Proof.
  intros Hlo Htable Htrans Hsource Hbus.
  destruct (scalar_ram_read_prefix (vb_ram_base board) (vb_ram_size board) walk reads ram ram
    (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans) Hbus) as [Hwalk _].
  destruct (scalar_served_singleton_read_route (vb_ram_base board) (vb_ram_size board)
    cfg cs priv tlb va lo (walk ++ reads) (mem_read_bytes ram pa lo) mid_tlb ram Hsource Hbus)
    as (pa' & attrs & walk' & reads' & _ & Htrans' & Hpma & Hallowed & Hchunks & Hwalk' & Hreads').
  destruct (scalar_source_direct_translation_ram_deterministic
    (vb_ram_base board) (vb_ram_size board) ram cfg cs tlb priv AccLoad va
    walk (TransOk pa mid_tlb) walk' (TransOk pa' mid_tlb) Htrans Htrans' Hwalk Hwalk')
    as [_ Hresult].
  injection Hresult as Hpa. subst pa'.
  pose proof (scalar_served_physical_read_in_board_ram 0x80000000 cs
    (effective_priv cs priv AccLoad) AccLoad pa lo attrs [] reads' (mem_read_bytes ram pa lo) ram
    ltac:(change (0 < 2147483648 <= 2147483648); lia) Hlo Hchunks Hreads') as Hrange.
  pose proof (proj1 (scalar_exact_board_ram_range_permissions 0x80000000 s pa lo false
    ltac:(lia) Hlo Hrange Htable)) as Hexact_pma.
  change (pma_check_range cfg pa (Z.of_nat lo) AccLoad false false = Some pma_ram_attrs) in Hexact_pma.
  rewrite Hexact_pma in Hpma. injection Hpma as Hattrs. subst attrs.
  exact (conj Hwalk (conj Hallowed Hrange)).
Qed.

Definition scalar_exact_board_split_load_trap_replay `{FloatOps}
    sys h s step_no tlb ic exc fva fetch_txns data_txns reported waiting final final_mem trace : Prop :=
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let htrap := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code exc) fva in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  sail_exception_outcome reported = HTrap false (exception_code exc) fva /\
  waiting = false /\ final_mem = mem /\ sys_ram sys_final = ram /\
  hart_tlb htrap = tlb /\ hart_icache htrap = ic /\
  hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) bus h ram
    (mkHartMacroObservation (sail_exception_outcome reported) (fetch_txns ++ data_txns)) htrap ram /\
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (sail_exception_outcome reported) /\
  scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
  R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.

Local Lemma scalar_exact_board_split_load_trap_replay_from_runs `{FloatOps}
    sys h s step_no tlb ic exc fva fetch_txns data_txns reported waiting final final_mem trace kfinal ktrace :
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let htrap := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code exc) fva in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  sail_exception_outcome reported = HTrap false (exception_code exc) fva ->
  hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) bus h ram
    (mkHartMacroObservation (HTrap false (exception_code exc) fva) (fetch_txns ++ data_txns)) htrap ram ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_step handle step_no false (fun _ => true) s mem false kfinal mem ktrace ->
  sail_macro_observes_hart_outcome handle step_no false s mem false ktrace
    (HTrap false (exception_code exc) fva) ->
  scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap kfinal ->
  R_scalar_exact_board_boundary 0x80000000 sys_final htrap kfinal ->
  scalar_exact_board_split_load_trap_replay sys h s step_no tlb ic exc fva fetch_txns data_txns
    reported waiting final final_mem trace.
Proof.
  intros ram mem htrap sys_final Hlabel Hsource Hactual Hrun Hobserve Hclock Hboundary.
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (Hwaiting & Hend & Hmem & Htrace).
  subst kfinal ktrace.
  assert (Hcache_frame : hart_tlb htrap = tlb /\ hart_icache htrap = ic).
  { unfold htrap, apply_trap, take_trap. cbn beta zeta.
    destruct (negb _ && _)%bool; split; reflexivity. }
  destruct Hcache_frame as [Htlb Hic].
  unfold scalar_exact_board_split_load_trap_replay.
  split; [exact Hlabel|]. split; [exact Hwaiting|]. split; [exact Hmem|].
  split; [reflexivity|]. split; [exact Htlb|]. split; [exact Hic|].
  rewrite Hlabel, Hwaiting.
  exact (conj Hsource (conj Hobserve (conj Hclock Hboundary))).
Qed.

Local Lemma scalar_split_load_fault_reported_label va fva exc error
    priv context pc fault_priv reported fault_pc :
  error = ST.Trap (priv, context, pc) ->
  sail_exception_outcome context = HTrap false (exception_code exc) fva ->
  ST.Trap (fault_priv, reported, fault_pc) = Sail.with_excinst_offset error (ST.Virtaddr va) ->
  sail_exception_outcome reported = HTrap false (exception_code exc) fva.
Proof.
  intros -> Hlabel Hoff.
  destruct (scalar_split_load_reported_trap priv context pc va)
    as (canonical & Hoffset & Hcanonical).
  assert (Hequal : canonical = reported).
  { pose proof (eq_trans Hoff Hoffset) as Hsame. now inversion Hsame. }
  subst canonical. exact (eq_trans Hcanonical Hlabel).
Qed.

Theorem scalar_exact_board_split_load_translation_trap_boundary_from_virtual `{FloatOps}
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
  sail_run handle
    (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) width
      (ST.Load ST.Data) false false false)
    (entry, mem) (Values.Err (ST.Trap (fault_priv, reported, fault_pc))) executed t_virtual ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  exists error t_info t_addr t_read tpre tpaging,
    sail_run handle (Sail.default_access_info (ST.Load ST.Data))
      (entry, mem) ai (entry, mem) t_info /\
    sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm)
      (ST.Load ST.Data) ai width) (entry, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (entry, mem) t_addr /\
    sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (entry, mem) (Values.Err error) executed t_read /\
    ST.Trap (fault_priv, reported, fault_pc) = Sail.with_excinst_offset error (ST.Virtaddr va) /\
    t_virtual = t_info ++ t_addr ++ t_read /\
    sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
      (entry, mem) (ST.register_lookup (ST.R_Privilege ST.cur_privilege) entry) (entry, mem) tpre /\
    sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
      (entry, mem) true (entry, mem) tpaging /\
    ((exists tlow,
        t_read = tpre ++ tpaging ++ tlow /\
        sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
          (ST.Load ST.Data) ai false false false) (entry, mem) (Values.Err error) executed tlow /\
        ((exists context exc walk t_translate t_trap,
            sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
              (ST.AccessInfo_eff_privilege ai))
              (entry, mem) (Values.Err (context, tt)) (entry, mem) t_translate /\
            tlow = t_translate ++ t_trap /\
            Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) t_translate = walk /\
            translate_addr_direct cfg cs tlb priv AccLoad va walk (TransFault exc) /\
            load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk
              (LoadFault exc va tlb) /\
            bus_txns_step bus walk ram ram /\
            error = ST.Trap (ST.register_lookup sail_priv_reg entry, context, sail_pc entry) /\
            executed = (entry, mem) /\
            scalar_exact_board_split_load_trap_replay sys h s step_no tlb ic exc va
              fetch_txns walk reported waiting final final_mem trace) \/
         scalar_load_fragment_physical_error va first ai (entry, mem) error executed tlow)) \/
     (exists pa_low (low : mword (8 * first)) mid_regs mid_tlb walk_low reads_low tlow thigh,
        t_read = tpre ++ tpaging ++ tlow ++ thigh /\
        sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
          (ST.Load ST.Data) ai false false false)
          (entry, mem) (Values.Ok (ST.Physaddr pa_low, low)) (mid_regs, mem) tlow /\
        sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va_high) second
          (ST.Load ST.Data) ai false false false)
          (mid_regs, mem) (Values.Err error) executed thigh /\
        translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
        scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, lo)]
          (walk_low ++ reads_low) (LoadOk (mem_read_bytes ram pa_low lo) mid_tlb) /\
        bus_txns_step bus (walk_low ++ reads_low) ram ram /\
        R_hart (set_tlb h mid_tlb) mid_regs /\
        R_scalar_direct_translation_cache mid_tlb mid_regs /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r mid_regs = ST.register_lookup r entry) /\
        ((exists context exc walk_high t_translate t_trap,
            let txns := (walk_low ++ reads_low) ++ walk_high in
            sail_run handle (Sail.translateAddr (ST.Virtaddr va_high) (ST.Load ST.Data)
              (ST.AccessInfo_eff_privilege ai))
              (mid_regs, mem) (Values.Err (context, tt)) (mid_regs, mem) t_translate /\
            thigh = t_translate ++ t_trap /\
            Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) t_translate = walk_high /\
            translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransFault exc) /\
            load_scalar_using translate_addr_direct cfg cs priv [] tlb va w txns
              (LoadFault exc va_high mid_tlb) /\
            bus_txns_step bus walk_high ram ram /\
            bus_txns_step bus txns ram ram /\
            error = ST.Trap (ST.register_lookup sail_priv_reg mid_regs, context, sail_pc mid_regs) /\
            executed = (mid_regs, mem) /\
            scalar_exact_board_split_load_trap_replay sys h s step_no mid_tlb ic exc va_high
              fetch_txns txns reported waiting final final_mem trace) \/
         scalar_load_fragment_physical_error va_high second ai (mid_regs, mem) error executed thigh))).
Proof.
  intros irqs mtime rom ram mem cs priv eff va raw entry width second va_high lo ai
    Hwidth Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hbounds
    Hsplit Hactive Hepc Hsd Htrap Hallow_low Hvirtual Hactual.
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
  destruct Hobs as (tpre & tpaging & Hpre & Hpage & Hcases).
  exists error, t_info, t_addr, t_read, tpre, tpaging.
  split; [exact Hinfo|]. split; [exact Haddr|]. split; [exact Hread|].
  split; [exact Hoff|]. split; [exact Htrace|]. split; [exact Hpre|]. split; [exact Hpage|].
  destruct Hcases as [(tlow & Hread_trace & Hlow_run & Hlow_case)
    | (pa_low & low & mid_regs & mid_tlb & walk_low & reads_low & tlow & thigh & Hread_trace
        & Hlow_run & Hhigh_run & Htrans_low & Hrange_low & Hbus_low & Hmid_rel & Hmid_cache
        & Hframe & Hhigh_case)].
  - left. exists tlow. split; [exact Hread_trace|]. split; [exact Hlow_run|].
    destruct Hlow_case as [(context & exc & walk & t_translate & t_trap & Htranslated &
      Hpiece_trace & Hptw & Htrans & Hload & Hwalk & Herr & Hraw_label & Hexecuted)
      | Hphysical].
    + left.
      pose proof (scalar_split_load_fault_reported_label va va exc error
        (ST.register_lookup sail_priv_reg entry) context (sail_pc entry)
        fault_priv reported fault_pc Herr Hraw_label Hoff) as Hlabel.
      destruct (Htrap exc va Hlabel) as [Hmachine Hvec].
      destruct (scalar_exact_board_two_fragment_load_low_fault_from_fetch
        sys h s step_no w signed imm rs rd tlb ic first exc fetch_txns walk fetched t_fetch
        Hwidth Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm
        Hbounds Hsplit Hactive Htrans Hwalk Hepc Hsd Hmachine Hvec)
        as (kfinal & ktrace & _ & Hsource & Hrun & Hobserve & Hclock & Hboundary').
      exists context, exc, walk, t_translate, t_trap.
      split; [exact Htranslated|]. split; [exact Hpiece_trace|]. split; [exact Hptw|].
      split; [exact Htrans|]. split; [exact Hload|]. split; [exact Hwalk|].
      split; [exact Herr|]. split; [exact Hexecuted|].
      exact (scalar_exact_board_split_load_trap_replay_from_runs sys h s step_no tlb ic
        exc va fetch_txns walk reported waiting final final_mem trace kfinal ktrace
        Hlabel Hsource Hactual Hrun Hobserve Hclock Hboundary').
    + right. exact Hphysical.
  - right. exists pa_low, low, mid_regs, mid_tlb, walk_low, reads_low, tlow, thigh.
    split; [exact Hread_trace|]. split; [exact Hlow_run|]. split; [exact Hhigh_run|].
    split; [exact Htrans_low|]. split; [exact Hrange_low|]. split; [exact Hbus_low|].
    split; [exact Hmid_rel|]. split; [exact Hmid_cache|]. split; [exact Hframe|].
    destruct Hhigh_case as [(context & exc & walk_high & t_translate & t_trap & Htranslated
      & Hpiece_trace & Hptw & Htrans_high & Hload & Hwalk_high & Hdata_bus & Herr & Hraw_label
      & Hexecuted) | Hphysical].
    + left.
      pose proof (scalar_split_load_fault_reported_label va va_high exc error
        (ST.register_lookup sail_priv_reg mid_regs) context (sail_pc mid_regs)
        fault_priv reported fault_pc Herr Hraw_label Hoff) as Hlabel.
      destruct (Htrap exc va_high Hlabel) as [Hmachine Hvec].
      assert (Hwidth8 : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
      assert (Hlo_nat : Z.of_nat lo = first) by (unfold lo; apply Z2Nat.id; lia).
      assert (Hlo : (1 <= lo <= 8)%nat) by (split; apply Nat2Z.inj_le; rewrite Hlo_nat; lia).
      destruct (scalar_exact_board_split_load_low_permissions cs priv tlb va pa_low mid_tlb lo
        walk_low reads_low s ram Hlo (scalar_exact_board_sv39_pma _ _ Hstart_controls)
        Htrans_low Hrange_low Hbus_low) as (Hwalk_low & Hcheck & Hrange).
      destruct (scalar_exact_board_two_fragment_load_high_fault_from_fetch
        sys h s step_no w signed imm rs rd tlb ic pa_low mid_tlb first exc
        fetch_txns walk_low walk_high fetched t_fetch Hwidth Hboundary Hwait Hnone Hsafe Hfetch
        Hpaging Hsatp Hstatus Hlegal Hpmm Hbounds Hsplit Hactive Htrans_low Htrans_high
        Hwalk_low Hwalk_high Hcheck Hrange Hepc Hsd Hmachine Hvec)
        as (_ & kfinal & ktrace & _ & _ & Hrun & Hobserve & Hclock & Hboundary').
      set (txns := (walk_low ++ reads_low) ++ walk_high).
      pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
      assert (Hfetch_decoded : fetch_instr_direct cfg h fetch_txns
        (FetchOk 4 raw (Some (I_Load w signed rd rs (sext64 imm))) tlb ic)).
      { unfold raw in Hsource_fetch. rewrite vm_decode_load in Hsource_fetch by exact Hwidth.
        exact Hsource_fetch. }
      assert (Hload_source : load_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h)
        tlb va w txns (LoadFault exc va_high mid_tlb)).
      { rewrite Hempty. exact Hload. }
      pose proof (bus_txns_step_append bus fetch_txns txns ram ram ram Hfetch_bus Hdata_bus) as Hall_bus.
      pose proof (scalar_source_load_fault_macro cfg translate_addr_direct irqs mtime h ram ram bus
        w imm signed rs rd raw tlb ic mid_tlb fetch_txns txns exc va_high
        Hempty Hwait Hnone Hfetch_decoded Hload_source Hall_bus) as Hsource.
      exists context, exc, walk_high, t_translate, t_trap. fold txns.
      split; [exact Htranslated|]. split; [exact Hpiece_trace|]. split; [exact Hptw|].
      split; [exact Htrans_high|]. split; [exact Hload|]. split; [exact Hwalk_high|].
      split; [exact Hdata_bus|]. split; [exact Herr|]. split; [exact Hexecuted|].
      exact (scalar_exact_board_split_load_trap_replay_from_runs sys h s step_no mid_tlb ic
        exc va_high fetch_txns txns reported waiting final final_mem trace kfinal ktrace
        Hlabel Hsource Hactual Hrun Hobserve Hclock Hboundary').
    + right. exact Hphysical.
Qed.
