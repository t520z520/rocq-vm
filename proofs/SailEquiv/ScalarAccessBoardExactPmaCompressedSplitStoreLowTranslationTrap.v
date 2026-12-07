(** * Reflect a low-fragment translation trap of a split compressed STORE *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv PCBridge ClockBridge FenceEquiv
  MemComposition LrScEquiv SigEquiv ICacheBoundary SailBoardInputs IrqEquivTimerProfile
  IrqEquivSourceMipBridge IrqEquivUpdateFull PmpEquiv Sv39EquivWalkRun
  ScalarAccessUpdateMip SailIrqUpdate JumpAlignment RvcAddiComposition
  ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan Sv39EquivWalkBody ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessSourceRamTrace RamChunks ScalarAccessAlignedVirtualLoad ScalarAccessTranslatedAlignment
  ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalize ScalarAccessBoardExactPmaLoadBoardFinishLength
  ScalarAccessCounterGates
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardSoftwareMip
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaObservedTrapFetchMatch
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaCompressedLoadReflect ScalarAccessActiveRvcInversion
  ScalarAccessExecuteStore ScalarAccessTrapHandler XRegBridge ScalarAccessPmaRangeComposition
  ScalarAccessSourceStoreTrapLength IrqEquivActive StoreBuffer.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslation
  ScalarAccessPaging ScalarAccessRvcOrdinaryStoreDecode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExecuteStoreInversion ScalarAccessStoreMacro
  ScalarAccessBoardExactPmaSplitStoreVirtualFaultReflect ScalarAccessTranslateWriteFaultSubruns
  ScalarAccessGeometry
  ScalarAccessBoardExactPmaStoreTranslationContext ScalarAccessSourceTranslationDeterminism.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_compressed_store_split_start h va w : option Z :=
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let room := 4096 - bv_unsigned va mod 4096 in
  if is_aligned va w then None
  else if translation_active cs eff && (room <? width_bytes_Z w) then Some room else None.

Lemma scalar_compressed_store_split_geometry h va w first :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  scalar_compressed_store_split_start h va w = Some first ->
  translation_active cs eff = true /\
  0 < first < width_bytes_Z w /\
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
    ST.returnM (first, width_bytes_Z w - first).
Proof.
  intros cs eff.
  unfold scalar_compressed_store_split_start.
  cbn beta zeta. fold cs eff.
  set (room := 4096 - bv_unsigned va mod 4096).
  destruct (is_aligned va w); [discriminate |].
  destruct (translation_active cs eff && (room <? width_bytes_Z w))%bool eqn:Hparts;
    [|discriminate].
  intro Hfirst. injection Hfirst as <-.
  apply Bool.andb_true_iff in Hparts as [Hpaged Hlt].
  apply Z.ltb_lt in Hlt.
  assert (Hpos : 0 < room).
  { unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
  assert (Hwidth : 1 <= width_bytes_Z w <= 8).
  { destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  split; [exact Hpaged |]. split; [lia |].
  pose proof (sail_scalar_page_split va (width_bytes_Z w) Hwidth) as Hsplit.
  unfold scalar_first_page_bytes in Hsplit. fold room in Hsplit.
  now rewrite Z.min_r in Hsplit by lia.
Qed.

Theorem scalar_exact_board_split_compressed_store_low_translation_trap_reflects `{FloatOps}
    initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace cause trap_address first walk exc :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let encoding := rvc_ordinary_store_encoding half in
  let instruction := rvc_store_instruction encoding in
  let w := rvc_store_width encoding in
  let rs1 := rvc_store_base encoding in
  let rs2 := rvc_store_data_register encoding in
  let imm := rvc_store_offset encoding in
  let redirected := ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let info := active_rvc_redirect_info half sampled instruction redirected false in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  rvc_ordinary_store_bits half ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1)
    (ST.F_RVC half) tlb1 fetched t_fetch ->
  scalar_compressed_store_split_start h va w = Some first ->
  translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  exists reported t_active,
    let htrap := apply_trap h_read false (exception_code exc) va in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    HTrap false cause trap_address = HTrap false (exception_code exc) va /\
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 2 (zext32 half) (Some (I_Store w rs1 rs2 (sext64 imm))) tlb1 ic1) /\
    sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem)
      (ST.Step_Execute
        (ST.Trap (ST.register_lookup sail_priv_reg entry, reported, sail_pc entry), info))
      (entry, mem) t_active /\
    store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb1
      va w (word_to_le_bytes w (read_xreg h rs2)) walk (StoreFault exc va [] tlb1) /\
    hart_tlb htrap = tlb1 /\ hart_icache htrap = ic1 /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false (exception_code exc) va) (fetch_txns ++ walk))
      htrap ram /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final htrap final /\
    scalar_board_controls_preserved s final.

Proof.
  intros rom ram mem s_irq sampled entry h_read encoding instruction w rs1 rs2 imm redirected
    va cs priv eff irqs mtime info ai Hinvariant Hform Hpmm_m Hmatch Hgeometry Htranslation Hwalk
    Hmacro Hobserve.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof Hmatch as (Hraw_fetch & Hfetch_bus & _ & Hsail_fetch & Hfetched & Hfetch_cache & Hfetch_frame).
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
  destruct (rvc_ordinary_store_decode_execute_agrees reject_effects fetched half Hform HC)
    as (Hdecode_source & Hdecode_run & Hredirect).
  pose proof Hraw_fetch as Hsource_fetch. rewrite Hdecode_source in Hsource_fetch.
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hfetch_bus)
    as Hfetch_safe.
  destruct (scalar_exact_board_compressed_data_entry h fetched tlb1 ic1 Hfetched Hfetch_cache)
    as (Hentry & Hentry_cache & _ & Hlanding).
  destruct (sail_run_hart_active_matched_rvc_redirect_execution_inversion board step_no
    sampled mem fetched half instruction redirected false t_dispatch [] t_fetch observed executed
    t_active HC Hdecode_run Hredirect Hdispatch Hreenter Hsail_fetch Hlanding Hactive)
    as (result & t_exec & Hexec & Hobs).
  assert (Hbody : sail_run handle
    (Sail.execute_STORE imm (ST.Regidx rs2) (ST.Regidx rs1) (width_bytes_Z w))
    (entry, mem) result executed t_exec) by exact Hexec.
  destruct (sail_execute_store_run_inversion handle imm (ST.Regidx rs1) (ST.Regidx rs2) w
    (entry, mem) result executed t_exec Hbody)
    as (value & write_state & [written|outer] & tread & twrite & Hread & Hwrite & Hresult & _).
  { rewrite Hobs, Hresult, (R_hart_active _ _ Hhart Hwait) in Houtcome. discriminate. }
  destruct (sail_rX_bits_runs reject_effects entry rs2) as [tread_expected HrX].
  rewrite <- (R_hart_xregs h_read entry Hentry rs2) in HrX.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ HrX) as Hread_expected.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hread Hread_expected)
    as (Hvalue & Hstate & _).
  subst value write_state result. rewrite Hobs in Hactive, Houtcome.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  destruct (scalar_exact_board_store_translation_fault_context h_read entry rom ram va walk exc
    Hentry Hentry_cache Hentry_controls Hpaging Hsatp Hlegal Htranslation Hwalk)
    as (exception & t_context & Hkind & Hcanonical_context & _).
  destruct (scalar_compressed_store_split_geometry h va w first Hgeometry)
    as (Hpaged & Hwidth & Hsplit).
  assert (Hlow_impossible : forall pa walk' tlb',
    translate_addr_direct cfg cs tlb1 priv AccStore va walk' (TransOk pa tlb') ->
    bus_txns_step bus walk' ram ram ->
    False).
  { intros pa walk' tlb' Htranslated Hserved.
    destruct (scalar_source_direct_translation_ram_deterministic
      (vb_ram_base board) (vb_ram_size board) ram cfg cs tlb1 priv AccStore va walk (TransFault exc)
      walk' (TransOk pa tlb') Htranslation Htranslated Hwalk Hserved) as (_ & Hwrong).
    discriminate Hwrong. }
  destruct (scalar_exact_board_split_store_virtual_translation_fault_reflects
    0x80000000 h_read entry rom ram rs1 imm w first (scalar_store_payload w (read_xreg h rs2))
    outer executed twrite Hsize Hwidth Hsplit Hpaged Hentry Hentry_cache Hpaging Hsatp
    Hentry_controls Hlegal Hstatus Hentry_pmm
    (fun pa walk' tlb' Htranslated Hserved => False_rect _ (Hlow_impossible pa walk' tlb' Htranslated Hserved))
    Hwrite) as (inner & t_info & t_addr & t_write & t_pre & t_page &
      _ & _ & _ & Hoffset & _ & _ & _ & Hfragment).
  destruct Hfragment as [Hlow_translation | [Hhigh_translation | [Hlow_physical | Hhigh_physical]]].
  2: { destruct Hhigh_translation as (pa_low & mid_regs & mid_tlb & reported & exc' & walk_low & walk_high
      & tlow & thigh & Hlow & Hserved & _).
    exact (False_rect _ (Hlow_impossible pa_low walk_low mid_tlb Hlow Hserved)). }
  2: { destruct Hlow_physical as (pa & pbmt & translated & trace_translate & tlow & _ & Htranslation_ok & _).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcanonical_context Htranslation_ok) as (Hwrong & _).
    discriminate Hwrong. }
  2: { destruct Hhigh_physical as (pa_low & mid_regs & mid_tlb & walk_low & tlow & pa & pbmt
      & translated & trace_translate & thigh & Hlow & Hserved & _).
    exact (False_rect _ (Hlow_impossible pa_low walk_low mid_tlb Hlow Hserved)). }
  destruct Hlow_translation as (reported & exc' & walk' & tlow & Htranslate & Hstored & Hserved &
    Hexecuted & Houter & Hreported_label & Hlow & _).
  subst executed.
  destruct (scalar_translate_and_write_regular_fault_subruns handle _ _ _ _ _ _ _ _ Hlow)
    as [(original & translated_error & trace_translate & t_trap & Htranslated & Htrap_run & _)
       | [Haddress | Hvalue]].
  2: { destruct Haddress as (pa & pbmt & translated & fault_pa & fault & address_state &
      trace_translate & t_ea & fault_va & addressed & t_fault_addr & t_fault_trap & Htranslation_ok & _).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcanonical_context Htranslation_ok) as (Hwrong & _).
    discriminate Hwrong. }
  2: { destruct Hvalue as (pa & pbmt & translated & addressed & address_state & fault_pa & fault &
      trace_translate & t_ea & t_value & fault_va & exception_state & t_fault_addr & t_fault_trap & Htranslation_ok & _).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcanonical_context Htranslation_ok) as (Hwrong & _).
    discriminate Hwrong. }
  destruct (scalar_source_direct_translation_ram_deterministic
    (vb_ram_base board) (vb_ram_size board) ram cfg cs tlb1 priv AccStore va walk (TransFault exc)
    walk' (TransFault exc') Htranslation Htranslate Hwalk Hserved) as (Hsame_walk & Hsame_exc).
  injection Hsame_exc as Hsame_exc. subst exc'.
  rewrite <- Hsame_walk in Hstored.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Htranslated Hcanonical_context)
    as (Hcontext & Htranslated_state & _).
  injection Hcontext as Hcontext. subst original translated_error.
  assert (Htrap_return : exists tr,
    sail_run handle (Sail.trap (scalar_address_exception_context exception va)) (entry, mem)
      (ST.Trap (ST.register_lookup sail_priv_reg entry,
        scalar_address_exception_context exception va, sail_pc entry)) (entry, mem) tr).
  { unfold Sail.trap, sail_priv_reg, sail_pc. eexists.
    econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap_return as [t_expected Htrap_return].
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Htrap_run Htrap_return) as (Hinner & _).
  rewrite Hinner in Hoffset.
  assert (Hreported :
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
  assert (Hstore : store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb1
    va w (word_to_le_bytes w (read_xreg h rs2)) walk (StoreFault exc va [] tlb1)).
  { rewrite Hempty.
    pose proof (scalar_store_payload_agrees w (read_xreg h rs2)) as Hbytes.
    change (store_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w
      (bv_to_little_endian (width_bytes_Z w) 8
        (bv_unsigned (scalar_store_payload w (read_xreg h rs2)))) walk
      (StoreFault exc va [] tlb1)) in Hstored.
    rewrite Hbytes in Hstored. exact Hstored. }
  assert (Hbus : bus_txns_step bus (fetch_txns ++ walk) ram ram).
  { exact (bus_txns_step_append bus fetch_txns walk ram ram ram Hfetch_bus Hwalk). }
  set (htrap := apply_trap h_read false (exception_code exc) va).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram)).
  assert (Hdrain : bus_txns_step bus
    (map drain_txn (hart_sbuf (apply_trap (set_sbuf h_read []) false (exception_code exc) va)))
    ram ram).
  { rewrite hart_sbuf_apply_trap. constructor. }
  pose proof (scalar_source_store_fault_macro_at_length cfg translate_addr_direct irqs mtime h ram ram ram bus
    w imm rs1 rs2 2 (zext32 half) tlb1 ic1 tlb1 fetch_txns walk exc va []
    Hempty Hwait Hnone Hsource_fetch Hstore Hbus Hdrain) as Hsource.
  cbn beta zeta in Hsource.
  fold h_read in Hsource.
  rewrite (IrqEquivActive.set_sbuf_nil_of_empty h_read Hempty) in Hsource.
  fold htrap in Hsource.
  assert (Htrap_empty : hart_sbuf htrap = []).
  { unfold htrap. rewrite hart_sbuf_apply_trap. exact Hempty. }
  rewrite Htrap_empty, app_nil_r, (IrqEquivActive.set_sbuf_nil_of_empty htrap Htrap_empty) in Hsource.
  pose proof (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb1
    priv AccStore va walk exc ram Hsize Htranslation Hwalk) as Hwalk_safe.
  assert (Hschedule : clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys_final).
  { eapply (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000)
      with (observation := mkHartMacroObservation (HTrap false (exception_code exc) va)
        (fetch_txns ++ walk)); [..|exact Hsource].
    - apply scalar_sail_board_ram_trace_routes.
    - exact (scalar_exact_boundary_single_hart _ _ _ _ Hboundary).
    - exact (scalar_exact_boundary_hart0 _ _ _ _ Hboundary).
    - eapply scalar_hart_ram_macro_trace_routable; [apply Forall_app; exact (conj Hfetch_safe Hwalk_safe) | exact Hsource]. }
  pose proof (scalar_board_sampled_data_register_frame s entry Hentry_frame) as Hframe.
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa entry))
    (MachineWord.N_to_word 1 1) = true).
  { unfold sail_r_misa in *. rewrite Hframe by (reflexivity || discriminate). exact HS. }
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
  destruct (scalar_exact_board_ordinary_trap_finalize_with_excinst_offset_with_controls
    0x80000000 sys h h_read s s_irq entry step_no exc exception va (ST.Virtaddr va) reported info
    t_update t_active Hboundary Hbody_mhartid Hkind Hentry Hwait Hbody_devices Hbody_mip Hentry_cache
    Hentry_controls_frame Hbody_res HS_body Hepc Hsd (fun _ => Hgva) (Hvec (exception_code exc))
    Hupdate Hirq_active Hreported Hactive Hschedule)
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
  exists reported, t_active.
  refine (conj Hlabel (conj Hsource_fetch (conj Hactive (conj Hstore _)))).
  destruct Htlb as [Htlb Hic].
  refine (conj Htlb (conj Hic (conj Hsource (conj Hwaiting (conj Hmemory (conj Hclock _)))))).
  split; [|exact Hcontrols].
  split.
  - eapply rt_trans; [exact Hreach|].
    destruct Hclock as [[Hschedule' _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule').
  - split; [|exact Hexact].
    change (icache_byte_matches_ram ram (hart_icache htrap)). now rewrite Hic.
Qed.
