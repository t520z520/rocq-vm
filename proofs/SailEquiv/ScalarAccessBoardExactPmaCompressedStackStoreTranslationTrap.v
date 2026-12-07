(** * Reflect an observed aligned C.SWSP and C.SDSP translation trap *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv PCBridge ClockBridge FenceEquiv
  MemComposition LrScEquiv SigEquiv ICacheBoundary SailBoardInputs IrqEquivTimerProfile
  IrqEquivSourceMipBridge IrqEquivUpdateFull PmpEquiv Sv39EquivWalkRun
  ScalarAccessUpdateMip SailIrqUpdate JumpAlignment RvcAddiComposition
  ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessSourceRamTrace RamChunks ScalarAccessAlignedVirtualLoad ScalarAccessExecuteStore
  ScalarAccessStoreMacro IrqEquivActive StoreBuffer
  ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardExactPmaSingletonStoreVirtualFaultReflect ScalarAccessBoardExactPmaStoreTranslationContext
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalize ScalarAccessSourceTranslationDeterminism
  ScalarAccessCounterGates
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardSoftwareMip
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaObservedTrapFetchMatch
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessSourceStoreTrapLength ScalarAccessBoardExactPmaLoadBoardFinishLength
  ScalarAccessRvcStackWordMemoryDecode ScalarAccessRvcStackDoublewordMemoryDecode
  ScalarAccessBoardExactPmaCompressedStackStoreReflect.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_aligned_compressed_stack_store_translation_trap_reflects `{FloatOps}
    initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    walk exc waiting final final_mem trace cause trap_address (wide : bool) :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let w := if wide then W8 else W4 in
  let imm := if wide then bv_zero_extend 12 (rvc_stack_doubleword_memory_offset true half)
    else bv_zero_extend 12 (rvc_stack_word_memory_offset true half) in
  let rs1 := rvc_x2 in
  let rs2 := bv_extract 2 5 half in
  let instruction := if wide then sail_rvc_stack_doubleword_memory_instruction true half
    else sail_rvc_stack_word_memory_instruction true half in
  let redirected := ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let info := active_rvc_redirect_info half sampled
    instruction redirected false in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  bv_extract 0 2 half = Z_to_bv 2 2 ->
  bv_extract 13 3 half = Z_to_bv 3 (if wide then 7 else 6) ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1)
    (ST.F_RVC half) tlb1 fetched t_fetch ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  exists exception reported t_translate t_active,
    let htrap := apply_trap h_read false (exception_code exc) va in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    let ctx := scalar_address_exception_context exception va in
    HTrap false cause trap_address = HTrap false (exception_code exc) va /\
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 2 (zext32 half) (Some (I_Store w rs1 rs2 (sext64 imm))) tlb1 ic1) /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
      (entry, mem) (Values.Err (ctx, tt)) (entry, mem) t_translate /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) t_translate = walk /\
    sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem)
      (ST.Step_Execute (ST.Trap (ST.register_lookup sail_priv_reg entry, reported, sail_pc entry), info))
      (entry, mem) t_active /\
    hart_tlb htrap = tlb1 /\ hart_icache htrap = ic1 /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false (exception_code exc) va) (fetch_txns ++ walk)) htrap ram /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final htrap final /\
    scalar_board_controls_preserved s final /\
    (scalar_pmm_disabled s PrivM -> scalar_pmm_disabled final PrivM).
Proof.
  intros rom ram mem s_irq sampled entry h_read w imm rs1 rs2 instruction redirected va bytes cs priv eff irqs mtime info ai
    Hinvariant Hq Hf Hmatch Hpmm_m Haligned Hknown Hknown_bus Hmacro Hobserve.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof Hmatch as (Hraw_fetch & _ & _ & _ & Hfetched & _ & Hfetch_frame).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa; reflexivity).
  assert (HC : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg fetched) =
      Z_to_bv 1 1).
    change (ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa) in Hmisa.
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hfetched)).
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hhart)) in Hmisa.
    change (Sail._get_Misa_C (csr_misa (hart_csr h)) = Z_to_bv 1 1).
    rewrite Hmisa. apply bv_eq. reflexivity. }
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hhart HS (scalar_exact_boundary_devices _ _ _ _ Hboundary)
    (scalar_exact_boundary_software_mip _ _ _ _ Hboundary))
    as (t_update & Hupdate & _ & Hmip & Hmask).
  destruct (scalar_exact_board_reachable_observed_sync_trap_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address
    Hinvariant Hmacro Hobserve)
    as (Hwait & observed & executed & t_irq & t_dispatch & t_active & txns & source &
      result_fetch & source_tlb & actual_fetched & actual_t_fetch & _ & Hirq_active &
      Hdispatch & Hactive & _ & Houtcome & _ & _).
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hgva & Hvec & Hpmm).
  assert (Hreenter : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hentry_frame : scalar_fetch_data_reg_frame sampled entry).
  { eapply scalar_fetch_data_reg_frame_trans with (s' := fetched).
    - intros r Htlb _. exact (Hfetch_frame r Htlb).
    - apply scalar_fetch_data_reg_frame_nextpc. }
  pose proof (scalar_board_controls_from_sampled_data_frame s entry Hentry_frame)
    as Hentry_controls_frame.
  assert (Hentry_controls : scalar_exact_board_sv39_controls 0x80000000 entry).
  { eapply scalar_exact_board_sv39_controls_frame.
    2: exact (scalar_exact_boundary_controls _ _ _ _ Hboundary).
    intros r Hin. apply Hentry_controls_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_controls_frame
    (Hpmm eff Hpmm_m)) as Hentry_pmm.
  assert (Hram : forall pa new_walk tlb',
    translate_addr_direct cfg cs tlb1 priv AccStore va new_walk (TransOk pa tlb') ->
    bus_txns_step bus new_walk ram ram -> 0x80000000 <= bv_unsigned pa).
  { intros pa new_walk tlb' Htrans Hbus.
    destruct (scalar_source_direct_translation_ram_deterministic
      (vb_ram_base board) (vb_ram_size board) ram cfg cs tlb1 priv AccStore va
      walk (TransFault exc) new_walk (TransOk pa tlb') Hknown Htrans Hknown_bus Hbus)
      as (_ & Himpossible).
    discriminate Himpossible. }
  destruct (scalar_exact_board_aligned_compressed_stack_store_active_reflects
    h sampled fetched rom ram step_no half tlb1 ic1 fetch_txns false t_dispatch [] t_fetch
    observed executed t_active wide Hq Hf HC Hmatch Hdispatch Hreenter Hpaging Hsatp Hstatus
    Hentry_pmm Hentry_controls Hlegal Haligned Hram Hactive)
    as (Hsource_fetch & Hfetch_bus & Hfetch_safe & Hentry & Hentry_cache & _ & result & t_exec &
      Hexec & Hobs & Hdata).
  rewrite Hobs in Hactive, Houtcome.
  destruct Hdata as [(pa & translated & tlb2 & old_walk & _ & _ & _ & _ & _ & _ & Hsuccess & _)
    | (outer & t_virtual & Herror & ->)].
  { rewrite Hsuccess, (R_hart_active _ _ Hhart Hwait) in Houtcome. discriminate. }
  pose proof (scalar_virtual_ranges_aligned va w (translation_active cs eff) Haligned) as Hranges.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  destruct (scalar_exact_board_store_translation_fault_context h_read entry rom ram va walk exc
    Hentry Hentry_cache Hentry_controls Hpaging Hsatp Hlegal Hknown Hknown_bus)
    as (exception & t_context & Hkind & Hcanonical_context & _).
  destruct (scalar_exact_board_singleton_store_virtual_translation_fault_reflects
    0x80000000 h_read entry rom ram rs1 imm w (scalar_store_payload w (read_xreg h rs2))
    outer executed t_virtual Hsize Hranges Hentry Hentry_cache Hpaging Hsatp
    Hentry_controls Hlegal Hstatus Hentry_pmm Herror)
    as (inner & t_info & t_addr & t_write & t_pre & t_page & t_fragment &
      _ & _ & _ & Hoffset & _ & _ & _ & _ & _ & Hfragment).
  destruct Hfragment as [(reported & original & exc' & walk' & t_translate & t_trap &
      Htranslate & Hstore & Hwalk & Hexecuted & Houter & Hreported_label &
      Htranslated & Htrap_run & _ & Hproject)
    | (pa & pbmt & translated & t_translate & Htranslated)].
  2: { destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcanonical_context Htranslated)
      as (Himpossible & _). discriminate Himpossible. }
  destruct (scalar_source_direct_translation_ram_deterministic
    (vb_ram_base board) (vb_ram_size board) ram cfg cs tlb1 priv AccStore va walk (TransFault exc)
    walk' (TransFault exc') Hknown Htranslate Hknown_bus Hwalk) as (Hsame_walk & Hsame_exc).
  injection Hsame_exc as Hsame_exc. subst exc' executed.
  rewrite <- Hsame_walk in Hstore, Hproject.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Htranslated Hcanonical_context)
    as (Hcontext & _).
  injection Hcontext as Hcontext. subst original.
  assert (Htrap_return : exists tr,
    sail_run handle (Sail.trap (scalar_address_exception_context exception va)) (entry, mem)
      (ST.Trap (ST.register_lookup sail_priv_reg entry,
        scalar_address_exception_context exception va, sail_pc entry)) (entry, mem) tr).
  { unfold Sail.trap, sail_priv_reg, sail_pc. eexists.
    econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap_return as [t_expected Htrap_return].
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Htrap_run Htrap_return)
    as (Hinner & _).
  rewrite Hinner in Hoffset.
  assert (Hreported_offset :
    ST.Trap (ST.register_lookup sail_priv_reg entry, reported, sail_pc entry) =
    Sail.with_excinst_offset
      (ST.Trap (ST.register_lookup sail_priv_reg entry,
        scalar_address_exception_context exception va, sail_pc entry)) (ST.Virtaddr va)).
  { exact (eq_trans (eq_sym Houter) Hoffset). }
  rewrite Houter in Hactive, Houtcome.
  assert (Hlabel : HTrap false cause trap_address = HTrap false (exception_code exc) va).
  { change (Some (sail_exception_outcome reported) = Some (HTrap false cause trap_address)) in Houtcome.
    rewrite Hreported_label in Houtcome. now inversion Houtcome. }
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no waiting
    final final_mem trace cause trap_address Hboundary Hwait Hmacro Hobserve) as Hnone.
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  assert (Hsource_store : store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb1
    va w bytes walk (StoreFault exc va [] tlb1)).
  { rewrite Hempty.
    pose proof (scalar_store_payload_agrees w (read_xreg h rs2)) as Hbytes.
    change (store_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w
      (bv_to_little_endian (width_bytes_Z w) 8
        (bv_unsigned (scalar_store_payload w (read_xreg h rs2)))) walk
      (StoreFault exc va [] tlb1)) in Hstore.
    rewrite Hbytes in Hstore. exact Hstore. }
  assert (Hbus : bus_txns_step bus (fetch_txns ++ walk) ram ram).
  { exact (bus_txns_step_append bus fetch_txns walk ram ram ram Hfetch_bus Hknown_bus). }
  set (htrap := apply_trap h_read false (exception_code exc) va).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram)).
  assert (Htrapped_empty : hart_sbuf htrap = []).
  { unfold htrap. rewrite hart_sbuf_apply_trap. exact Hempty. }
  assert (Hdrain : bus_txns_step bus
    (map drain_txn (hart_sbuf (apply_trap (set_sbuf h_read []) false (exception_code exc) va)))
    ram ram).
  { rewrite hart_sbuf_apply_trap. constructor. }
  pose proof (scalar_source_store_fault_macro_at_length cfg translate_addr_direct irqs mtime h ram ram ram bus
    w imm rs1 rs2 2 (zext32 half) tlb1 ic1 tlb1 fetch_txns walk exc va []
    Hempty Hwait Hnone Hsource_fetch Hsource_store Hbus Hdrain) as Hsource.
  cbn beta zeta in Hsource.
  fold h_read in Hsource.
  rewrite (IrqEquivActive.set_sbuf_nil_of_empty h_read Hempty) in Hsource.
  fold htrap in Hsource.
  rewrite Htrapped_empty, app_nil_r,
    (IrqEquivActive.set_sbuf_nil_of_empty htrap Htrapped_empty) in Hsource.
  pose proof (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb1
    priv AccStore va walk exc ram Hsize Hknown Hknown_bus) as Hwalk_safe.
  assert (Hschedule : clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys_final).
  { eapply (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000)
      with (observation := mkHartMacroObservation (HTrap false (exception_code exc) va)
        (fetch_txns ++ walk)); [..|exact Hsource].
    - apply scalar_sail_board_ram_trace_routes.
    - exact (scalar_exact_boundary_single_hart _ _ _ _ Hboundary).
    - exact (scalar_exact_boundary_hart0 _ _ _ _ Hboundary).
    - eapply scalar_hart_ram_macro_trace_routable; [apply Forall_app; now split | exact Hsource]. }
  pose proof (scalar_board_sampled_data_register_frame s entry Hentry_frame) as Hframe.
  assert (Hbody_devices : R_sail_board_devices sys entry).
  { pose proof (scalar_exact_boundary_devices _ _ _ _ Hboundary) as [[Hmsip Hcmp Htime] Hsignals].
    constructor.
    - constructor; rewrite (Hframe _) by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !(Hframe _) by (reflexivity || discriminate). }
  assert (Hbody_mip : scalar_mip_software_frame (hart_csr h_read) entry).
  { apply (scalar_software_mip_frame_congr cs _ s_irq entry); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw, SailIrqUpdate.r_mip.
      rewrite Hentry_frame by discriminate.
      unfold sampled.
      now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hbody_res : R_sail_reservation (hart_reservation h_read) entry).
  { pose proof (scalar_exact_boundary_reservation _ _ _ _ Hboundary) as Hreserve.
    unfold R_sail_reservation in Hreserve |- *.
    rewrite (Hframe sail_reservation_addr_reg) by (reflexivity || discriminate).
    exact Hreserve. }
  assert (Hbody_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0).
  { rewrite (Hframe (ST.R_bitvector_64 ST.mhartid)) by (reflexivity || discriminate).
    exact (scalar_exact_boundary_mhartid _ _ _ _ Hboundary). }
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa entry))
    (MachineWord.N_to_word 1 1) = true).
  { unfold sail_r_misa in *. rewrite Hframe by (reflexivity || discriminate). exact HS. }
  destruct (scalar_exact_board_ordinary_trap_finalize_with_excinst_offset_with_controls
    0x80000000 sys h h_read s s_irq entry step_no exc exception va (ST.Virtaddr va) reported info
    t_update t_active Hboundary Hbody_mhartid Hkind Hentry Hwait Hbody_devices Hbody_mip Hentry_cache
    Hentry_controls_frame Hbody_res HS_body Hepc Hsd (fun _ => Hgva) (Hvec (exception_code exc))
    Hupdate Hirq_active Hreported_offset Hactive Hschedule)
    as (expected & expected_trace & Hcanonical & _ & Hclock & Hexact & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmacro Hcanonical)
    as (Hwaiting & Hend & Hmemory & Htrace).
  subst expected expected_trace.
  assert (Htlb : hart_tlb htrap = tlb1 /\ hart_icache htrap = ic1).
  { unfold htrap, apply_trap, take_trap. cbn beta zeta.
    destruct (negb _ && _)%bool; split; reflexivity. }
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
    fetch_txns 2 (zext32 half) (decode16 half) tlb1 ic1 ram
    Hsize Hcoherent Hraw_fetch Hfetch_bus)) as Hcoherent_fetch.
  exists exception, reported, t_translate, t_active.
  refine (conj Hlabel (conj Hsource_fetch (conj Htranslated (conj Hproject (conj Hactive _))))).
  destruct Htlb as [Htlb Hic].
  refine (conj Htlb (conj Hic (conj Hsource (conj Hwaiting (conj Hmemory (conj Hclock _)))))).
  split.
  2: exact (conj Hcontrols (scalar_board_controls_frame_pmm s final PrivM Hcontrols)).
  split.
  - eapply rt_trans; [exact Hreach|].
    destruct Hclock as [[Hschedule' _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule').
  - split; [|exact Hexact].
    change (icache_byte_matches_ram ram (hart_icache htrap)). now rewrite Hic.
Qed.
