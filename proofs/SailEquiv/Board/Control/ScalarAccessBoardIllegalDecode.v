(** * Clocked board trap for a successfully fetched illegal instruction *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge FenceEquiv
  SeqMacro SeqMacroOutcome BoundaryOutcomeAgreement RamChunks StoreBuffer
  IrqEquivTimerProfile ScalarAccessUpdateMip ScalarAccessSampledNoIrq
  IrqEquivUpdateFull SailIrqUpdate MacroSchedule SailBoardInputs ClintEquiv_Profile SigEquiv
  IrqEquivSourceMipBridge IrqEquivTrapBoundary PrivEquiv_MretSretMacro
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls
  ScalarAccessBoardSoftwareMip ScalarAccessBoardCachePostlude ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardFetchFaultMacro
  ScalarAccessIllegalDispatch ScalarAccessFetchDataFrame IrqEquivActive
  ScalarAccessSupervisorTrap EcallEbreakEquiv ScalarAccessOrdinaryTrapHandler ScalarAccessOrdinaryTrapState ScalarAccessOrdinaryTrapBoardFrame
  ScalarAccessTrappedMacro LrScEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_illegal_macro_from_fetch `{FloatOps}
    ram_size sys h s step_no txns len raw decoded tlb' ic fetch_result :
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
  let exc := ExcIllegalInstr in
  let exception := ST.E_Illegal_Instr tt in
  let fva := zext64 raw in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception fva in
  let outcome := HTrap false code fva in
  let delegated := (negb (bool_decide (priv = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target_priv := if delegated then ST.Supervisor else ST.Machine in
  let htrap := apply_trap (set_icache (set_tlb h tlb') ic) false code fva in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (forall sampled, R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk len raw decoded tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) fetch_result (fetched, mem) trace /\
      R_hart (set_tlb h tlb') fetched /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  (forall sampled fetched tf td tr,
    R_hart (set_tlb h tlb') fetched ->
    sail_run handle (Sail.fetch tt) (sampled, mem) fetch_result (fetched, mem) tf ->
    sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) td ->
    sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) false (sampled, mem) tr ->
    ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
    exists info trace,
      ST.instr_info_instbits info = raw /\
      sail_run handle (Sail.run_hart_active step_no) (sampled, mem)
        (ST.Step_Execute (ST.Illegal_Instruction tt, info))
        (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) len), mem) trace) ->
  (fetch_instr_direct cfg h txns (FetchOk len raw decoded tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun result event => (result, event)) cfg irqs mtime h (outcome, HBus txns) htrap) ->
  Forall scalar_ram_load_store_success txns ->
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
  intros board cfg irqs mtime ram rom s_irq handle mem bus cs priv exc exception fva code ctx outcome delegated vec
    target_priv htrap sys_final Hboundary HS Hwait Hnone Hfetch_op Hactive_op Hsource_op Htrace_success HEPC Hsd
    Hmachine Hvec Hclock.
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
  destruct (Hfetch_op sampled Hsample Hsample_cache
    (scalar_board_sv39_controls_frame s sampled Hsample_frame Hcontrols))
    as (Hsource & Hbus & fetched & tf & Hfetch & Hfetched & Hfetched_cache & Hframe).
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) len)).
  destruct (scalar_fetch_data_hart_frame_at len h s_irq fetched body tlb' ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & _ & _).
  assert (Hbody_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r body = ST.register_lookup r s).
  { intros r Htlb Hnext Hinc Hnot_mip. unfold body, put_sail_nextpc.
    rewrite register_lookup_set_other, Hframe by assumption.
    unfold sampled, s_irq. rewrite sample_retirement_lookup_other by exact Hinc.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
  { now rewrite Hbody_lookup by (reflexivity || discriminate). }
  assert (Hclock_body : Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) body) target_priv = ('b"0")).
  { now rewrite Hbody_lookup by (reflexivity || discriminate). }
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (Hactive_op sampled fetched tf td [] Hfetched Hfetch Hdispatch Hreenter Hlanding)
    as (info & tb & Hraw & Hactive).
  assert (Hkind : scalar_address_exception exc exception) by exact ScalarIllegalInstr.
  destruct (scalar_address_exception_postlude_agrees board mem (set_icache (set_tlb h tlb') ic) body
    exc exception fva Hkind Hbody Hwait HS_body HEPC Hsd Hmachine Hvec Hclock_body)
    as (handler & th & Hhandler & Hhandler_state & Hhandler_active & Htrigger & Hfinal).
  assert (Hcontext : Sail.make_instr_exception_context (ST.E_Illegal_Instr tt) (zext64 raw) =
    scalar_address_exception_context exception fva).
  { exact (scalar_illegal_instr_exception_context raw). }
  assert (Hhandler' : sail_run handle
    (Sail.handle_exception (Sail.make_instr_exception_context (ST.E_Illegal_Instr tt) (zext64 raw)))
    (body, mem) tt (handler, mem) th).
  { rewrite Hcontext. exact Hhandler. }
  destruct (scalar_sail_illegal_macro_observed_from_handler board step_no s mem s_irq body
    handler info raw ti tb th Hraw Hirq (R_hart_active h s_irq Hirq_rel Hwait)
    Hactive Hhandler' Hhandler_active Htrigger) as (trace & Hmacro & Houtcome).
  change (sail_macro_observes_hart_outcome handle step_no false s mem false trace
    (sail_exception_outcome
      (Sail.make_instr_exception_context (ST.E_Illegal_Instr tt) (zext64 raw)))) in Houtcome.
  rewrite Hcontext, (scalar_address_exception_outcome exc exception fva Hkind) in Houtcome.
  assert (Hsource_macro : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation outcome txns) htrap ram).
  { assert (Hempty : hart_sbuf htrap = []) by (unfold htrap; rewrite hart_sbuf_apply_trap; exact Hbuffer).
    rewrite <- (set_sbuf_nil_of_empty htrap Hempty) at 1.
    replace txns with (txns ++ map drain_txn (hart_sbuf htrap)) at 1
      by now rewrite Hempty, app_nil_r.
    eapply LabeledMacro with (event := HBus txns) (h1 := htrap) (b1 := ram).
    - exact Hbuffer.
    - apply LabeledBoundaryBus. exact (Hsource_op Hsource).
    - exact Hbus.
    - rewrite Hempty. constructor. }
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
  assert (Hcache_final : R_scalar_direct_translation_cache (hart_tlb htrap) final).
  { replace (hart_tlb htrap) with tlb'.
    - apply (scalar_direct_cache_lookup_frame tlb' body final Hcache_final').
      apply (scalar_direct_cache_lookup_frame tlb' fetched body); [|exact Hfetched_cache].
      unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity.
    - unfold htrap, apply_trap. cbn [set_icache set_tlb hart_csr hart_priv hart_pc]. fold cs priv.
      destruct (take_trap cs priv (hart_pc h) false code fva) as [[p pc] nextcs]. reflexivity. }
  assert (Hmip_final : scalar_mip_software_frame (hart_csr htrap) final).
  { eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq).
    - unfold htrap, apply_trap. cbn [set_icache set_tlb hart_csr hart_priv hart_pc].
      unfold take_trap. fold cs priv code delegated.
      cbn beta zeta. destruct delegated; reflexivity.
    - unfold htrap, apply_trap. cbn [set_icache set_tlb hart_csr hart_priv hart_pc].
      unfold take_trap. fold cs priv code delegated.
      cbn beta zeta. destruct delegated; reflexivity.
    - rewrite Hmip_final'. unfold sail_mip_raw, body, put_sail_nextpc.
      rewrite register_lookup_set_other, Hframe by (reflexivity || discriminate).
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
  assert (Hreservation : ST.register_lookup sail_reservation_addr_reg final =
      ST.register_lookup sail_reservation_addr_reg s).
  { unfold final.
    rewrite Hhandler_state, scalar_trap_macro_lookup_other by reflexivity.
    transitivity (ST.register_lookup sail_reservation_addr_reg body).
    - destruct delegated;
        [apply supervisor_sync_store_state_frame | apply sync_write_state_frame]; discriminate.
    - apply Hbody_lookup; reflexivity || discriminate. }
  exists final, trace. split; [exact Hsource_macro|]. split; [exact Hmacro|].
  split; [exact Houtcome|]. split; [exact Hexecution|].
  split; [|exact (conj Hcontrols_final Hreservation)].
  apply (scalar_macro_execution_boundary _ _ _ _ _ _ _ _ Hexecution). constructor; assumption.
Qed.
