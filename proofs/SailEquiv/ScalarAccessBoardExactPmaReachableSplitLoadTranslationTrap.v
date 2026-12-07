(** * Close a reachable split LOAD translation trap from a served source fetch *)
From Stdlib Require Import List ZArith Lia Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv ClockBridge PCBridge FenceEquiv ICacheBoundary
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
  MemComposition.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Local Lemma scalar_exact_board_split_load_trap_reachable_endpoint `{FloatOps}
    initial_ram disk sectors sys h s step_no tlb ic exc fva fetch_txns data_txns reported
    waiting final final_mem trace :
  let ram := sys_ram sys in
  let trapped := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code exc) fva in
  let sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  icache_byte_matches_ram ram ic ->
  scalar_exact_board_split_load_trap_replay sys h s step_no tlb ic exc fva fetch_txns data_txns
    reported waiting final final_mem trace ->
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final trapped final.
Proof.
  intros ram trapped sys_final (Hreach & _ & _) Hcoherent Hreplay.
  destruct Hreplay as (_ & _ & _ & Hram & _ & Hic & _ & _ & [[Hsteps _ _] _] & Hboundary).
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hboundary].
    change (sys_ram sys_final = ram) in Hram.
    change (hart_icache trapped = ic) in Hic.
    rewrite Hram, Hic. exact Hcoherent.
Qed.

Theorem scalar_exact_board_reachable_split_load_translation_trap `{FloatOps}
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
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  exists fetched t_fetch fault_priv context fault_pc executed t_virtual,
    let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
    scalar_exact_board_fetch_match h sampled rom ram fetch_txns
      (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch /\
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) width
        (ST.Load ST.Data) false false false)
      (entry, mem) (Values.Err (ST.Trap (fault_priv, context, fault_pc))) executed t_virtual /\
    sail_exception_outcome context = HTrap false cause trap_address /\
    ((exists exc fva data_tlb data_txns,
      let trapped := apply_trap (set_icache (set_tlb h data_tlb) ic) false (exception_code exc) fva in
      let sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram) in
      scalar_exact_board_split_load_trap_replay sys h s step_no data_tlb ic exc fva
        fetch_txns data_txns context waiting final final_mem trace /\
      scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final trapped final /\
      load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_txns
        (LoadFault exc fva data_tlb) /\
      bus_txns_step bus data_txns ram ram /\
      ((fva = va /\ data_tlb = tlb /\
        translate_addr_direct cfg cs tlb priv AccLoad va data_txns (TransFault exc) /\
        executed = (entry, mem)) \/
       (exists pa_low (low : mword (8 * first)) mid_regs walk_low reads_low walk_high tlow,
         fva = va_high /\ data_txns = (walk_low ++ reads_low) ++ walk_high /\
         sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
           (ST.Load ST.Data) ai false false false)
           (entry, mem) (Values.Ok (ST.Physaddr pa_low, low)) (mid_regs, mem) tlow /\
         translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low data_tlb) /\
         scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, lo)]
           (walk_low ++ reads_low) (LoadOk (mem_read_bytes ram pa_low lo) data_tlb) /\
         bus_txns_step bus (walk_low ++ reads_low) ram ram /\
         R_hart (set_tlb h data_tlb) mid_regs /\
         R_scalar_direct_translation_cache data_tlb mid_regs /\
         translate_addr_direct cfg cs data_tlb priv AccLoad va_high walk_high (TransFault exc) /\
         bus_txns_step bus walk_high ram ram /\
         executed = (mid_regs, mem)))) \/
     (exists error,
       ST.Trap (fault_priv, context, fault_pc) = Sail.with_excinst_offset error (ST.Virtaddr va) /\
       ((exists tlow,
         sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
           (ST.Load ST.Data) ai false false false) (entry, mem) (Values.Err error) executed tlow /\
         scalar_load_fragment_physical_error va first ai (entry, mem) error executed tlow) \/
        (exists pa_low (low : mword (8 * first)) mid_regs mid_tlb walk_low reads_low tlow thigh,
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
         scalar_load_fragment_physical_error va_high second ai (mid_regs, mem) error executed thigh)))).
Proof.
  intros irqs mtime rom ram mem cs priv eff va raw width second va_high lo ai sampled
    Hinvariant Hwait Hwidth Hsource_fetch Hfetch_bus Hbounds Hsplit Hactive Hsource_route Hactual Hobs.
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
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
    fetch_txns 4 raw (decode32 raw) tlb ic ram Hsize Hcoherent Hsource_fetch Hfetch_bus)) as Hcache_fetch.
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
    destruct (scalar_translate_and_read_success_translation handle (ST.Virtaddr va)
      first ai (entry, mem) low_end low_trace (ST.Physaddr pa) data Hfragment)
      as (translated & pbmt & metadata & t_translate & t_read & Htranslated & _ & _).
    destruct (scalar_exact_board_translation_reflects 0x80000000 0 (set_tlb h tlb) entry
      rom ram AccLoad va (Values.Ok (ST.Physaddr pa, pbmt, metadata)) translated t_translate
      Hsize Hentry Hentry_cache Hpaging Hsatp Hcontrols Hlegal Sv39PermLoad Htranslated)
      as (walk & outcome & Hsource & Hwalk & _ & Hout).
    destruct outcome as [source_pa tlb'|exc]; cbn beta iota zeta in Hout.
    - destruct Hout as (Haddr & _). inversion Haddr; subst source_pa.
      exact (Hsource_route pa walk tlb' Hsource Hwalk).
    - destruct Hout as (original & fault & Herror & _). discriminate Herror. }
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
  destruct (scalar_exact_board_split_load_translation_trap_boundary_from_virtual sys h s step_no w
    signed imm rs rd tlb ic first fetch_txns fetched t_fetch waiting final final_mem trace
    fault_priv context fault_pc executed t_virtual Hwidth Hboundary Hwait Hnone Hmatch
    Hpaging Hsatp Hstatus Hlegal Heffective_pmm Hbounds Hsplit Hactive Hepc Hsd Hhandler
    Hroute Hvirtual Hactual)
    as (error & t_info & t_addr & t_read & tpre & tpaging & _ & _ & _ & Hoff & _ & _ & _ & Hcases).
  exists fetched, t_fetch, fault_priv, context, fault_pc, executed, t_virtual. fold entry.
  split; [exact Hmatch|]. split; [exact Hvirtual|]. split; [exact Hlabel|].
  destruct Hcases as [(tlow & _ & Hlow_run & Hlow_case)
    | (pa_low & low & mid_regs & mid_tlb & walk_low & reads_low & tlow & thigh & _
        & Hlow_run & Hhigh_run & Htrans_low & Hrange_low & Hbus_low & Hmid_rel & Hmid_cache
        & _ & Hhigh_case)].
  - destruct Hlow_case as [(_ & exc & walk & _ & _ & _ & _ & _ & Htrans & Hload & Hwalk & _
      & Hexecuted & Hreplay) | Hphysical].
    + left. exists exc, va, tlb, walk.
      split; [exact Hreplay|].
      split; [exact (scalar_exact_board_split_load_trap_reachable_endpoint initial_ram disk sectors
        sys h s step_no tlb ic exc va fetch_txns walk context waiting final final_mem trace
        Hinvariant Hcache_fetch Hreplay)|].
      split; [exact Hload|]. split; [exact Hwalk|].
      left. exact (conj eq_refl (conj eq_refl (conj Htrans Hexecuted))).
    + right. exists error. split; [exact Hoff|].
      left. exists tlow. exact (conj Hlow_run Hphysical).
  - destruct Hhigh_case as [(_ & exc & walk_high & _ & _ & _ & _ & _ & Htrans_high & Hload &
      Hwalk_high & Hdata_bus & _ & Hexecuted & Hreplay) | Hphysical].
    + set (txns := (walk_low ++ reads_low) ++ walk_high).
      left. exists exc, va_high, mid_tlb, txns.
      split; [exact Hreplay|].
      split; [exact (scalar_exact_board_split_load_trap_reachable_endpoint initial_ram disk sectors
        sys h s step_no mid_tlb ic exc va_high fetch_txns txns context waiting final final_mem trace
        Hinvariant Hcache_fetch Hreplay)|].
      split; [exact Hload|]. split; [exact Hdata_bus|].
      right. exists pa_low, low, mid_regs, walk_low, reads_low, walk_high, tlow.
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Hlow_run|].
      split; [exact Htrans_low|]. split; [exact Hrange_low|]. split; [exact Hbus_low|].
      split; [exact Hmid_rel|]. split; [exact Hmid_cache|]. split; [exact Htrans_high|].
      exact (conj Hwalk_high Hexecuted).
    + right. exists error. split; [exact Hoff|]. right.
      exists pa_low, low, mid_regs, mid_tlb, walk_low, reads_low, tlow, thigh.
      split; [exact Hlow_run|]. split; [exact Hhigh_run|]. split; [exact Htrans_low|].
      split; [exact Hrange_low|]. split; [exact Hbus_low|]. split; [exact Hmid_rel|].
      exact (conj Hmid_cache Hphysical).
Qed.
