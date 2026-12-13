(** * Clocked scalar-board access fault for misaligned AMO.W and AMO.D *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps.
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

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_amo_fault_skip_register board mem s out trace
    (r : ST.register) (k : ST.type_of_register r -> ST.M unit) :
  let handle := sail_scalar_physical_effects board in
  sail_run handle (ST.Defs.bind (ST.Defs.read_reg r) k) (s, mem) tt (out, mem) trace ->
  exists tr, sail_run handle (k (ST.register_lookup r s)) (s, mem) tt (out, mem) tr.
Proof.
  intros handle Hrun.
  change (sail_run handle (SI.Next (SI.RegRead r None) k)
    (s, mem) tt (out, mem) trace) in Hrun.
  apply MemComposition.sail_run_inv in Hrun.
  cbn beta iota zeta in Hrun.
  destruct Hrun as (value & state & tr & _ & Hreg & Hrun).
  change (Some (ST.register_lookup r s, (s, mem)) = Some (value, state)) in Hreg.
  inversion Hreg; subst. now exists tr.
Qed.

(** The two leading register reads in [handle_exception] select the same
    privilege and PC carried by the generated AMO fault report. *)
Local Lemma scalar_amo_fault_dispatch board mem s handler ctx info trace :
  let handle := sail_scalar_physical_effects board in
  sail_run handle (Sail.handle_exception ctx) (s, mem) tt (handler, mem) trace ->
  exists tdispatch, sail_run handle
    (ST.Defs.bind (Sail.transform_exception_context ctx info) (fun ctx' =>
      ST.Defs.bind (Sail.exception_handler (ST.register_lookup sail_priv_reg s) ctx' (sail_pc s))
        Sail.set_next_pc))
    (s, mem) tt (handler, mem) tdispatch.
Proof.
  intros handle Hrun.
  unfold Sail.handle_exception in Hrun.
  destruct (scalar_amo_fault_skip_register board mem s handler _
    (ST.R_Privilege ST.cur_privilege) _ Hrun) as [tp Hnext].
  cbn beta in Hnext.
  destruct (scalar_amo_fault_skip_register board mem s handler _
    (ST.R_bitvector_64 ST.PC) _ Hnext) as [tdispatch Hdispatch].
  exists tdispatch.
  rewrite transform_exception_context_no_h, MemComposition.bind_return.
  exact Hdispatch.
Qed.

Theorem scalar_sail_board_address_trap_macro_from_fetch `{FloatOps}
    ram_size sys h s step_no (raw : word32) txns tlb' ic
    (source_insn : Instr) (sail_insn : ST.instruction) fva exc exception :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception fva in
  let outcome := HTrap false code fva in
  let delegated := (negb (bool_decide (priv = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target_priv := if delegated then ST.Supervisor else ST.Machine in
  let h_read := set_icache (set_tlb h tlb') ic in
  let htrap := apply_trap h_read false code fva in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (forall sampled, R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched t_fetch t_decode,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched t_decode /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  scalar_address_exception exc exception ->
  (forall body, R_hart h_read body ->
    scalar_board_controls_preserved s body ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true ->
    exists execute_trace,
      sail_run handle (Sail.execute sail_insn)
        (body, mem) (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body))
        (body, mem) execute_trace) ->
  (fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun result event => (result, event)) cfg irqs mtime h (outcome, HBus txns) htrap) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    target_priv = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome txns) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_board_boundary sys_final htrap final /\
    scalar_board_controls_preserved s final /\
    ST.register_lookup sail_reservation_addr_reg final =
      ST.register_lookup sail_reservation_addr_reg s.
Proof.
  intros board cfg irqs mtime ram rom s_irq handle mem bus cs priv
    code ctx outcome delegated vec target_priv h_read htrap sys_final
    Hboundary HS Hwait Hnone Hfetch_op Htrace_success Hkind Hexec_op Hsource_step
    HEPC Hsd Hmachine Hvec Hclock.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware].
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  set (sampled := sample_retirement_state s_irq).
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  pose proof (scalar_board_controls_through_irq_sample s) as Hsample_frame.
  assert (Hsample_cache : R_scalar_direct_translation_cache (hart_tlb h) sampled).
  { apply (scalar_direct_cache_lookup_frame (hart_tlb h) s); [|exact Hcache].
    unfold sampled. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).
  assert (Hsample_misa : ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s).
  { unfold sampled, s_irq.
    now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. }
  destruct (Hfetch_op sampled Hsample Hsample_cache
    (scalar_board_sv39_controls_frame s sampled Hsample_frame Hcontrols) Hsample_misa)
    as (Hsource & Hbus & fetched & tf & tdecode & Hfetch & Hdecode_registers & Hfetched_cache & Hframe).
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
  assert (Hclock_body : Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) body) target_priv = ('b"0")).
  { now rewrite Hbody_lookup by (reflexivity || discriminate). }
  pose proof (scalar_board_controls_through_translation s fetched body Hframe
    ltac:(intros; reflexivity)) as Hbody_controls.
  destruct (Hexec_op body Hbody Hbody_controls HS_body) as (texecute & Hexec).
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
  destruct (scalar_address_exception_postlude_agrees board mem h_read body
    exc exception fva Hkind Hbody Hwait HS_body HEPC Hsd Hmachine Hvec Hclock_body)
    as (handler & th & Hhandler & Hhandler_state & Hhandler_active & Htrigger & Hfinal).
  destruct (scalar_amo_fault_dispatch board mem body handler ctx
    (active_base_instruction_info sampled raw sail_insn false) th Hhandler)
    as [thandler Hhandler_dispatch].
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hactive_irq.
  assert (Hmacro_and_trace : exists trace, sail_macro_step handle step_no false (fun _ => true)
    s mem false (tick_clock_state (interrupt_try_step_state handler)) mem trace).
  { destruct (sail_macro_active_trap_from_handler handle step_no false s mem s_irq mem
      body mem handler mem (ST.register_lookup sail_priv_reg body) ctx (sail_pc body)
      (active_base_instruction_info sampled raw sail_insn false) ti tb thandler
      (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hirq)
      Hactive_irq
      (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hactive)
      (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hhandler_dispatch)
      Hhandler_active Htrigger) as [trace Hrun].
    exists trace. unfold sail_macro_step in *. now apply ScalarAccessRetiredMacro.scalar_run_register_handler. }
  destruct Hmacro_and_trace as [trace Hmacro].
  assert (Houtcome : sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome).
  { refine (sail_scalar_macro_observes_active board step_no false (fun _ => true)
      s mem s_irq mem body mem _ mem _ false ti tb trace outcome
      Hirq Hactive_irq Hactive Hmacro _).
    change (Some (sail_exception_outcome ctx) = Some outcome).
    exact (f_equal (@Some HartOutcome)
      (scalar_address_exception_outcome exc exception fva Hkind)). }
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
  set (final := tick_clock_state (interrupt_try_step_state handler)) in *.
  assert (Hbody_dev : R_sail_board_devices sys body).
  { destruct Hdev as [[Hmsip Hcmp Htime] Hsig]. constructor.
    - constructor; rewrite Hbody_lookup by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !Hbody_lookup by (reflexivity || discriminate). }
  destruct (scalar_address_trap_board_frame sys htrap ram body priv code fva (hart_pc htrap)
    delegated Hbody_dev) as (Hdevices_final & Hcontrols_final' & Hcache_final' & Hmip_final').
  change (handler = put_sail_nextpc
    (if delegated then supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) fva
      else sync_write_state body (sail_pc body) (Z_to_bv 6 code) fva) (hart_pc htrap))
    in Hhandler_state.
  rewrite <- Hhandler_state in Hdevices_final, Hcontrols_final', Hcache_final', Hmip_final'.
  fold final in Hdevices_final, Hcontrols_final', Hcache_final', Hmip_final'.
  assert (Hcontrols_final : scalar_board_controls_preserved s final).
  { intros r Hin. rewrite (Hcontrols_final' r Hin). unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hbody_lookup; reflexivity || discriminate. }
  assert (Hreservation_final : ST.register_lookup sail_reservation_addr_reg final =
      ST.register_lookup sail_reservation_addr_reg s).
  { unfold final. rewrite Hhandler_state, scalar_trap_macro_lookup_other by reflexivity.
    destruct delegated;
      first [rewrite supervisor_sync_store_state_frame by discriminate |
             rewrite sync_write_state_frame by discriminate];
      apply Hbody_lookup; reflexivity || discriminate. }
  assert (Hcache_final : R_scalar_direct_translation_cache (hart_tlb htrap) final).
  { replace (hart_tlb htrap) with tlb'.
    - exact (scalar_direct_cache_lookup_frame tlb' body final Hcache_final' Hbody_cache).
    - unfold htrap, h_read, apply_trap. cbn [set_icache set_tlb hart_csr hart_priv hart_pc]. fold cs priv.
      destruct (take_trap cs priv (hart_pc h) false code fva) as [[p pc] nextcs]. reflexivity. }
  assert (Hmip_final : scalar_mip_software_frame (hart_csr htrap) final).
  { eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq).
    - unfold htrap, h_read, apply_trap. cbn [set_icache set_tlb hart_csr hart_priv hart_pc].
      unfold take_trap. fold cs priv code delegated.
      cbn beta zeta. destruct delegated; reflexivity.
    - unfold htrap, h_read, apply_trap. cbn [set_icache set_tlb hart_csr hart_priv hart_pc].
      unfold take_trap. fold cs priv code delegated.
      cbn beta zeta. destruct delegated; reflexivity.
    - rewrite Hmip_final'. unfold sail_mip_raw. rewrite Hbody_frame by discriminate.
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  assert (Hrequests : scalar_ram_macro_requests board txns).
  { exact (scalar_successful_ram_transactions_routable board txns ram ram Htrace_success Hbus). }
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys_final).
  { eapply scalar_sail_board_source_macro_realizes_sys_steps with
      (observation := mkHartMacroObservation outcome txns); try eassumption.
    exact (scalar_sail_board_ram_trace_routes ram_size). }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final htrap final).
  { exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s
      htrap final ram trace Hschedule Hmacro (R_hart_sbuf_nil _ _ Hfinal) Hfinal Hdevices_final Hcache_final
      Hcontrols_final Hmip_final). }
  exists final, trace. split; [exact Hsource_macro|]. split; [exact Hmacro|].
  split; [exact Houtcome|]. split; [exact Hexecution|].
  split; [|now split].
  apply (scalar_macro_execution_boundary _ _ _ _ _ _ _ _ Hexecution). constructor; assumption.
Qed.

Theorem scalar_sail_board_amo_misaligned_macro_from_fetch `{FloatOps}
    ram_size sys h s step_no (raw : word32) txns tlb' ic aw op aq rl rd rs1 rs2 :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccAMO in
  let fva := read_xreg h rs1 in
  let source_insn := I_AMO aw op aq rl rd rs1 rs2 in
  let sail_insn := ST.AMO (sail_amoop_of_vm op, aq, rl, ST.Regidx rs2, ST.Regidx rs1,
    width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd) in
  let exc := ExcStoreAccessFault in
  let exception := ST.E_SAMO_Access_Fault tt in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception fva in
  let outcome := HTrap false code fva in
  let delegated := (negb (bool_decide (priv = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target_priv := if delegated then ST.Supervisor else ST.Machine in
  let h_read := set_icache (set_tlb h tlb') ic in
  let htrap := apply_trap h_read false code fva in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (forall sampled, R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched t_fetch t_decode,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched t_decode /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  is_aligned fva (atomic_width_to_access aw) = false ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    target_priv = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome txns) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_board_boundary sys_final htrap final.
Proof.
  intros board cfg irqs mtime ram rom s_irq handle mem bus cs priv eff fva source_insn sail_insn
    exc exception code ctx outcome delegated vec target_priv h_read htrap sys_final
    Hboundary HS Hwait Hnone Hfetch_op Htrace_success Halign Hprofile Hsatp Hstatus Hpmm
    HEPC Hsd Hmachine Hvec Hclock.
  assert (Hexec : forall body, R_hart h_read body ->
    scalar_board_controls_preserved s body ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true ->
    exists execute_trace,
      sail_run handle (Sail.execute sail_insn)
        (body, mem) (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body))
        (body, mem) execute_trace).
  { intros body Hbody Hbody_controls HS_body.
    assert (Hpmm_body : scalar_pmm_disabled body eff).
    { eapply scalar_board_controls_frame_pmm; eassumption. }
    pose proof (scalar_paging_registers_from_hart h_read body eff Hbody Hprofile Hsatp) as Hpaging_body.
    destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
    pose (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
    destruct (sail_board_amo_setup_from_profile board h_read body mem (sail_amoop_of_vm op)
      aq rl rs1 aw (rh_xregs _ _ Hbody) (R_mc_mstatus _ _ (rh_machine_csrs _ _ Hbody))
      (rh_privilege _ _ Hbody) Hmpv Hmpp HS_body Hpmm_body Hpaging_body)
      as (tinfo & taddr & tpriv & Hinfo & Haddr & Hpriv_read).
    assert (Hgva : Sail.access_is_gva ai = false).
    { unfold ai, Sail.access_is_gva. cbn beta iota zeta. destruct eff; reflexivity. }
    destruct (scalar_sail_board_execute_amo_misaligned board body mem op aq rl rs1 rs2 rd aw ai
      fva tinfo taddr Halign Hgva Hinfo Haddr) as (tp & tfault & Hexecute).
    eexists. exact Hexecute. }
  pose proof (scalar_source_amo_misaligned_direct cfg irqs mtime h txns 4 raw tlb' ic aw
    op aq rl rd rs1 rs2 Hwait Hnone) as Hsource.
  destruct (scalar_sail_board_address_trap_macro_from_fetch ram_size sys h s step_no raw txns tlb' ic
    source_insn sail_insn fva exc exception Hboundary HS Hwait Hnone Hfetch_op Htrace_success
    ScalarAccessStore Hexec (fun Hfetch => Hsource Hfetch Halign) HEPC Hsd Hmachine Hvec Hclock)
    as (final & trace & Hstep & Hsail & Hobs & Hexecution & Hfinal & _ & _).
  exists final, trace. exact (conj Hstep (conj Hsail (conj Hobs (conj Hexecution Hfinal)))).
Qed.
