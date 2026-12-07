(** * Exact address trap composition with RAM page-walk transactions *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge FenceEquiv MachineRegisterEquiv
  SeqMacro SeqMacroOutcome BoundaryOutcomeAgreement RamChunks
  IrqEquivTimerProfile ScalarAccessUpdateMip ScalarAccessSampledNoIrq
  IrqEquivUpdateFull SailIrqUpdate MacroSchedule SailBoardInputs ClintEquiv_Profile SigEquiv
  IrqEquivSourceMipBridge IrqEquivTrapBoundary PrivEquiv_MretSretMacro
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls
  ScalarAccessBoardSoftwareMip ScalarAccessBoardCachePostlude ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardFetchFaultMacro
  ScalarAccessSupervisorTrap EcallEbreakEquiv ScalarAccessOrdinaryTrapHandler ScalarAccessOrdinaryTrapState ScalarAccessOrdinaryTrapBoardFrame.
From RocqVMProofs.SailEquiv Require Import MemComposition EcallEbreakEquiv_TrapDispatch
  IrqEquivActive ActiveOpImm ScalarAccessActiveLoad ScalarAccessRetiredMacro ScalarAccessMacroObservation
  ScalarAccessFetchDataFrame ScalarAccessCounterGates ScalarAccessPointerMask ScalarAccessPaging StoreBuffer
  SatpModePreservation ScalarPagingProfilePreservation ScalarMstatusModePreservation
  ScalarAccessAmoMisaligned ScalarAccessBoardPagedAmoExecute AmoEquivRam PmpEquiv
  LrScEquiv ScalarAccessTrappedMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaAlignedLoadPmpTrap ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardAmoMisaligned ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardDispatchAmoMisaligned ScalarAccessBoardPagedAmoExecute
  ScalarAccessAmoEncoding ScalarAccessAmoSailDecode ScalarAccessSourceRamTrace MacroSchedule
  ICacheBoundary ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardInitialBare
  ScalarAccessBoardClockSchedule RamChunks Sv39EquivWalkRun ScalarAccessAtomicNoncanonicalFault.
Import ListNotations.
Open Scope Z_scope.

(** Pair the faulting instruction with the TLB installed by fetch and with
    a data page walk whose bus transactions leave RAM unchanged. *)
Theorem scalar_exact_board_address_trap_from_fetch_and_walk `{FloatOps}
    ram_size sys h s step_no (raw : word32) fetch_bus walk tlb' ic
    (source_insn : Instr) (sail_insn : ST.instruction) fva exc exception :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let txns := (fetch_bus ++ walk)%list in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception fva in
  let outcome := HTrap false code fva in
  let delegated := (negb (bool_decide (priv = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb') ic in
  let htrap := apply_trap h_read false code fva in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus fetch_bus ram ram /\
    exists fetched t_fetch t_decode,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched t_decode /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  bus_txns_step bus walk ram ram ->
  Forall scalar_ram_load_store_success txns ->
  scalar_address_exception exc exception ->
  (forall body, R_hart h_read body ->
    scalar_board_controls_preserved s body ->
    R_scalar_direct_translation_cache tlb' body ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true ->
    exists execute_trace,
      sail_run handle (Sail.execute sail_insn)
        (body, mem) (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body))
        (body, mem) execute_trace /\
      Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) execute_trace = walk) ->
  (fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (Some source_insn) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun result event => (result, event)) cfg irqs mtime h (outcome, HBus txns) htrap) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome txns) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary ram_size sys_final htrap final /\
    (exists body active_trace execute_trace,
      R_hart h_read body /\
      sail_run handle (Sail.run_hart_active step_no) (sampled, mem)
        (ST.Step_Execute (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body),
          active_base_instruction_info sampled raw sail_insn false))
        (body, mem) active_trace /\
      sail_run handle (Sail.execute sail_insn)
        (body, mem) (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body))
        (body, mem) execute_trace /\
      Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) execute_trace = walk).
Proof.
  intros board cfg irqs mtime ram rom s_irq sampled handle mem bus txns cs priv
    code ctx outcome delegated vec h_read htrap sys_final
    Hboundary Hwait Hnone Hfetch_op Hwalk Htrace_success Hkind Hexec_op Hsource_step
    HEPC Hsd Hmachine Hvec.
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hhart0.
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hbuffer.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hrel.
  pose proof (scalar_exact_boundary_devices _ _ _ _ Hboundary) as Hdev.
  pose proof (scalar_exact_boundary_cache _ _ _ _ Hboundary) as Hcache.
  pose proof (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) as Hsoftware.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { rewrite (scalar_exact_board_boundary_misa sys h s ram_size Hboundary). reflexivity. }
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).
  destruct Hfetch_op
    as (Hsource & Hfetch_bus & fetched & tf & tdecode & Hfetch & Hdecode_registers & Hfetched_cache & Hframe).
  assert (Hbus : bus_txns_step bus txns ram ram).
  { unfold txns. eapply bus_txns_step_append; eassumption. }
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hdecode_registers) as Hdecode.
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched body tlb' ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & _ & Hbody_frame).
  assert (Hbody_lookup : forall r, r <> sail_tlb_reg -> r <> sail_nextpc_reg ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r body = ST.register_lookup r s).
  { intros r Htlb Hnext Hinc Hnot_mip. rewrite Hbody_frame by assumption.
    unfold s_irq. rewrite sample_retirement_lookup_other by exact Hinc.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hbody_cache : R_scalar_direct_translation_cache tlb' body).
  { apply (scalar_direct_cache_lookup_frame tlb' fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
  { now rewrite Hbody_lookup by (reflexivity || discriminate). }
  pose proof (scalar_board_controls_through_translation s fetched body Hframe
    ltac:(intros; reflexivity)) as Hbody_controls.
  destruct (Hexec_op body Hbody Hbody_controls Hbody_cache HS_body) as (texecute & Hexec & Hwalk_trace).
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_base handle
    ltac:(intros T e [regs memory]; reflexivity) ltac:(intros; reflexivity)
    ltac:(intros; reflexivity)
    sampled mem fetched mem fetched mem body mem step_no raw sail_insn
    false td [] tf tdecode _ (outcome := ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body))
    Hdispatch Hreenter Hfetch Hdecode Hlanding I Hexec)
    as (tb & Hactive).
  assert (Hsource_macro : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation outcome txns) htrap ram).
  { assert (Htrap_empty : hart_sbuf htrap = []).
    { unfold htrap. rewrite hart_sbuf_apply_trap. exact Hbuffer. }
    rewrite <- (set_sbuf_nil_of_empty htrap Htrap_empty) at 1.
    replace txns with (txns ++ map drain_txn (hart_sbuf htrap)) at 1
      by now rewrite Htrap_empty, app_nil_r.
    eapply LabeledMacro with (event := HBus txns) (h1 := htrap) (b1 := ram).
    - exact Hbuffer.
    - apply LabeledBoundaryBus.
      exact (Hsource_step Hsource).
    - exact Hbus.
    - rewrite Htrap_empty. constructor. }
  assert (Hrequests : scalar_ram_macro_requests board txns).
  { exact (scalar_successful_ram_transactions_routable board txns ram ram Htrace_success Hbus). }
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys_final).
  { exact (scalar_sail_board_source_macro_realizes_sys_steps ram_size
      (scalar_sail_board_ram_trace_routes _) sys h htrap (mkHartMacroObservation outcome txns) ram
      Hsingle Hhart0 Hrequests Hsource_macro). }
  assert (Hbody_dev : R_sail_board_devices sys body).
  { destruct Hdev as [[Hmsip Hcmp Htime] Hsig]. constructor.
    - constructor; rewrite Hbody_lookup by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !Hbody_lookup by (reflexivity || discriminate). }
  assert (Hbody_mip : scalar_mip_software_frame (hart_csr h_read) body).
  { apply (scalar_software_mip_frame_congr cs _ s_irq body); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw. rewrite Hbody_frame by discriminate.
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hbody_res : R_sail_reservation (hart_reservation h_read) body).
  { unfold R_sail_reservation. rewrite Hbody_lookup by (reflexivity || discriminate).
    exact (scalar_exact_boundary_reservation _ _ _ _ Hboundary). }
  assert (Hbody_hartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0).
  { rewrite Hbody_lookup by (reflexivity || discriminate).
    exact (scalar_exact_boundary_mhartid _ _ _ _ Hboundary). }
  destruct (scalar_exact_board_ordinary_trap_finalize_from_active ram_size sys h h_read s s_irq body
    step_no exc exception fva _ ti tb Hboundary Hbody_hartid
    Hkind Hbody Hwait Hbody_dev Hbody_mip Hbody_cache Hbody_controls Hbody_res HS_body
    HEPC Hsd Hmachine Hvec Hirq (R_hart_active h s_irq Hirq_rel Hwait) Hactive Hschedule)
    as (final & trace & Hsail & Hobs & Hexecution & Hfinal).
  exists final, trace.
  split; [exact Hsource_macro|]. split; [exact Hsail|]. split; [exact Hobs|].
  split; [exact Hexecution|]. split; [exact Hfinal|].
  exists body, tb, texecute. exact (conj Hbody (conj Hactive (conj Hexec Hwalk_trace))).
Qed.

(** The source trap retains the fetched TLB and reports the data walk. *)
Theorem scalar_source_atomic_translation_fault_with_walk `{FloatOps}
    cfg irqs mtime h ins aw rs1 access lrsc fetch_bus walk len raw tlb ic exc :
  let va := read_xreg h rs1 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  fetch_instr_direct cfg h fetch_bus (FetchOk len raw (Some ins) tlb ic) ->
  hart_sbuf h = [] ->
  scalar_atomic_source_access ins aw rs1 access lrsc ->
  is_aligned va (atomic_width_to_access aw) = true ->
  translate_addr_direct cfg cs tlb priv access va walk (TransFault exc) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HTrap false (exception_code exc) va, HBus (fetch_bus ++ walk))
    (apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code exc) va).
Proof.
  intros va cs priv Hwait Hnone Hfetch Hbuffer Hshape Halign Htranslate.
  refine (@StepUsing_AtomicTransOrProtFault H translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h fetch_bus walk len raw tlb ic
    ins aw rs1 access lrsc exc tlb Hwait Hnone Hfetch Hbuffer _ Halign _).
  - destruct ins; cbn [scalar_atomic_source_access] in Hshape; try contradiction;
      destruct Hshape as [<- [<- [<- <-]]].
    + left. now repeat eexists.
    + right. left. now repeat eexists.
    + right. right. now repeat eexists.
  - left. split; [exact Htranslate|reflexivity].
Qed.
