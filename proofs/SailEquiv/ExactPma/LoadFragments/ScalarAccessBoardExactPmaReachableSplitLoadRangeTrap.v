(** * Close a reachable split LOAD range trap from a served source fetch *)
From Stdlib Require Import List ZArith Lia Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv ClockBridge PCBridge FenceEquiv
  SeqMacroOutcome BoundaryOutcomeAgreement IrqEquivUpdateFull PrivEquiv_MretSretMacro
  ScalarAccessPointerMask ScalarMstatusModePreservation ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessReadRunInversion ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect
  ScalarAccessBoardExactPmaObservedSplitLoadTranslationTrap
  ScalarAccessBoardControls ScalarAccessBoardCachePostlude ScalarAccessBoardTranslationProfile
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaEncodedLoadTrapInversion
  ScalarAccessSourceBoardMacro ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule
  MemComposition ScalarAccessBoardExactPmaObservedSplitLoadRangeTrap
  ScalarAccessBoardExactPmaSuccessfulLoadFragmentRoute
  ScalarAccessBoardTraceRegisterFrame
  ScalarAccessBoardExactPmaRamOutcomeAdapters ScalarAccessBoardExactPmaRamRoundInvariant.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_reachable_split_load_range_trap_from_fragment_routes_with_controls `{FloatOps}
    initial_ram disk sectors sys h s step_no w (signed : bool) (imm : bv 12) (rs rd : reg_id)
    first fetch_txns tlb ic waiting final final_mem trace cause trap_address :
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
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let lo := Z.to_nat first in
  let hi := Z.to_nat second in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  (w = W8 -> signed = true) ->
  fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus fetch_txns ram ram ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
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
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  exists fetched t_fetch exc data_tlb data_txns trapped sys',
    cause = exception_code exc /\
    scalar_exact_board_fetch_match h sampled rom ram fetch_txns
      (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, lo); (va_high, hi)] data_txns
      (LoadFault exc trap_address data_tlb) /\
    bus_txns_step bus data_txns ram ram /\
    hart_tlb trapped = data_tlb /\ hart_icache trapped = ic /\
    sys_ram sys' = ram /\ final_mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns)) trapped ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' trapped final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' trapped final /\
    scalar_board_controls_preserved s final.
Proof.
  intros irqs mtime rom ram mem cs priv eff va raw width second va_high lo hi ai sampled
    Hinvariant Hwait Hwidth Hsource_fetch Hfetch_bus Hbounds Hsplit Hactive Hroute_low Hroute_high Hactual Hobs.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intro Hmachine.
    change (translation_active cs eff = true) in Hactive.
    rewrite Hmachine in Hactive. discriminate. }
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no waiting final
    final_mem trace cause trap_address Hboundary Hwait Hactual Hobs) as Hnone.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule sys h s
    fetch_txns raw tlb ic ram Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hsource_fetch Hfetch_bus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  destruct (scalar_exact_board_encoded_load_trap_has_virtual_error sys h s step_no w signed imm rs rd
    tlb ic fetch_txns fetched t_fetch waiting final final_mem trace cause trap_address Hboundary Hwait
    Hwidth Hmatch Hpaging Hsatp Hstatus Heffective_pmm Hactual Hobs)
    as (fault_priv & context & fault_pc & executed & t_virtual & Hvirtual & Hlabel).
  set (entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  pose proof Hmatch as (_ & _ & _ & _ & Hfetched & Hcache & Hfetch_frame).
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
  assert (Hroute : forall pa data low_end low_trace,
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
      (ST.Load ST.Data) ai false false false)
      (entry, mem) (Values.Ok (ST.Physaddr pa, data)) low_end low_trace ->
    0x80000000 <= bv_unsigned pa).
  { intros pa data low_end low_trace Hfragment.
    assert (Hwidth8 : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
    assert (Hfirst_width : 0 < first <= 8) by lia.
    exact (proj1 (scalar_exact_board_successful_load_fragment_ram_base_from_pma_route
      0x80000000 (set_tlb h tlb) entry rom ram va pa first ai data low_end low_trace
      Hsize Hfirst_width Hentry Hentry_cache Hpaging Hsatp Hcontrols Hlegal
      eq_refl (Hroute_low pa) Hfragment)). }
  assert (Hhandler : forall exc fva,
    sail_exception_outcome context = HTrap false (exception_code exc) fva ->
    let code := exception_code exc in
    let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)).
  { intros exc fva _ code delegated vec. split.
    - intros _. exact Hstatus_bits.
    - exact (Hvec code). }
  destruct (scalar_exact_board_split_load_range_trap_boundary_from_virtual_with_controls sys h s step_no w
    signed imm rs rd tlb ic first fetch_txns fetched t_fetch waiting final final_mem trace
    fault_priv context fault_pc executed t_virtual Hwidth Hboundary Hwait Hnone Hmatch
    Hpaging Hsatp Hstatus Hlegal Heffective_pmm Hbounds Hsplit Hactive Hepc Hsd Hhandler
    Hroute Hroute_low Hroute_high Hvirtual Hactual)
    as (exc & target & data_tlb & data_txns & translated & original & error & t_info & t_addr & t_read &
      _ & _ & _ & _ & Hload & Hdata & Hreplay & Hfinal_controls).
  destruct Hreplay as (Hreflected & _ & Hmemory & Hram & Htlb & Hic & Hsource & _ & Hclock & Hboundary').
  assert (Hcause : cause = exception_code exc) by congruence.
  assert (Htarget : target = trap_address) by congruence.
  subst target.
  rewrite Hlabel in Hsource.
  set (trapped := apply_trap (set_icache (set_tlb h data_tlb) ic) false (exception_code exc) trap_address).
  set (sys' := scalar_source_board_tick (scalar_source_board trapped sys ram)).
  pose proof (scalar_exact_board_reachable_ram_round_invariant initial_ram disk sectors
    sys h s step_no sys' trapped final ram fetch_txns data_txns 4 raw (decode32 raw) tlb ic
    (HTrap false cause trap_address) Hinvariant Hsource_fetch Hfetch_bus Hsource Hic Hram
    (fun _ Hcoherent => Hcoherent) Hclock Hboundary') as Hnext.
  exists fetched, t_fetch, exc, data_tlb, data_txns, trapped, sys'.
  split; [exact Hcause|]. split; [exact Hmatch|]. split; [exact Hload|]. split; [exact Hdata|].
  split; [exact Htlb|]. split; [exact Hic|]. split; [exact Hram|]. split; [exact Hmemory|].
  split; [exact Hsource|]. split; [exact Hclock|]. split; [exact Hnext|].
  exact Hfinal_controls.
Qed.

Theorem scalar_exact_board_reachable_split_load_range_trap_from_fragment_routes `{FloatOps}
    initial_ram disk sectors sys h s step_no w (signed : bool) (imm : bv 12) (rs rd : reg_id)
    first fetch_txns tlb ic waiting final final_mem trace cause trap_address :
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
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let lo := Z.to_nat first in
  let hi := Z.to_nat second in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  (w = W8 -> signed = true) ->
  fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus fetch_txns ram ram ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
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
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  exists fetched t_fetch exc data_tlb data_txns trapped sys',
    cause = exception_code exc /\
    scalar_exact_board_fetch_match h sampled rom ram fetch_txns
      (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, lo); (va_high, hi)] data_txns
      (LoadFault exc trap_address data_tlb) /\
    bus_txns_step bus data_txns ram ram /\
    hart_tlb trapped = data_tlb /\ hart_icache trapped = ic /\
    sys_ram sys' = ram /\ final_mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns)) trapped ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' trapped final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' trapped final /\
    (Forall (sail_event_preserves_register (ST.R_bitvector_64 ST.mseccfg)) trace ->
     scalar_board_controls_preserved s final).
Proof.
  intros irqs mtime rom ram mem cs priv eff va raw width second va_high lo hi ai sampled
    Hinvariant Hwait Hwidth Hfetch Hfetch_bus Hbounds Hsplit Hactive Hroute_low Hroute_high
    Hactual Hobs.
  destruct (scalar_exact_board_reachable_split_load_range_trap_from_fragment_routes_with_controls
    initial_ram disk sectors sys h s step_no w signed imm rs rd first fetch_txns tlb ic
    waiting final final_mem trace cause trap_address Hinvariant Hwait Hwidth Hfetch Hfetch_bus
    Hbounds Hsplit Hactive Hroute_low Hroute_high Hactual Hobs)
    as (fetched & t_fetch & exc & data_tlb & data_txns & trapped & sys' & Hcause & Hmatch &
      Hload & Hdata & Htlb & Hic & Hram & Hmemory & Hsource & Hclock & Hnext & Hcontrols).
  exists fetched, t_fetch, exc, data_tlb, data_txns, trapped, sys'.
  split; [exact Hcause|]. split; [exact Hmatch|]. split; [exact Hload|]. split; [exact Hdata|].
  split; [exact Htlb|]. split; [exact Hic|]. split; [exact Hram|]. split; [exact Hmemory|].
  split; [exact Hsource|]. split; [exact Hclock|]. split; [exact Hnext|].
  exact (fun _ => Hcontrols).
Qed.

Theorem scalar_exact_board_reachable_split_load_range_trap `{FloatOps}
    initial_ram disk sectors sys h s step_no w (signed : bool) (imm : bv 12) (rs rd : reg_id)
    first fetch_txns tlb ic waiting final final_mem trace cause trap_address :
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
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let lo := Z.to_nat first in
  let hi := Z.to_nat second in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  (w = W8 -> signed = true) ->
  fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus fetch_txns ram ram ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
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
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  exists fetched t_fetch exc data_tlb data_txns trapped sys',
    cause = exception_code exc /\
    scalar_exact_board_fetch_match h sampled rom ram fetch_txns
      (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, lo); (va_high, hi)] data_txns
      (LoadFault exc trap_address data_tlb) /\
    bus_txns_step bus data_txns ram ram /\
    hart_tlb trapped = data_tlb /\ hart_icache trapped = ic /\
    sys_ram sys' = ram /\ final_mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns)) trapped ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' trapped final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' trapped final /\
    (Forall (sail_event_preserves_register (ST.R_bitvector_64 ST.mseccfg)) trace ->
     scalar_board_controls_preserved s final).
Proof.
  intros irqs mtime rom ram mem cs priv eff va raw width second va_high lo hi ai sampled
    Hinvariant Hwait Hwidth Hsource_fetch Hfetch_bus Hbounds Hsplit Hactive _ Hroute_low Hroute_high
    Hactual Hobs.
  exact (scalar_exact_board_reachable_split_load_range_trap_from_fragment_routes
    initial_ram disk sectors sys h s step_no w signed imm rs rd first fetch_txns tlb ic
    waiting final final_mem trace cause trap_address Hinvariant Hwait Hwidth Hsource_fetch Hfetch_bus
    Hbounds Hsplit Hactive Hroute_low Hroute_high Hactual Hobs).
Qed.
