(** * Exact-PMA board trap for the all-zero compressed instruction *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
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
  ScalarAccessTrappedMacro LrScEquiv WfiBoundary JumpAlignment SailRunDeterminism
  RvcAddiComposition EcallEbreakEquiv_CDecode
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchCoherence ICacheBoundary
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_exact_illegal_zero_half : word16 := Z_to_bv 16 0.
Local Definition illegal_zero_word : word32 := BitOps.zext32 scalar_exact_illegal_zero_half.

Lemma scalar_exact_illegal_zero_source_decode :
  decode16 scalar_exact_illegal_zero_half = None.
Proof. reflexivity. Qed.

Lemma scalar_exact_illegal_zero_tval :
  zext64 (BitOps.zext32 scalar_exact_illegal_zero_half) = Z_to_bv 64 0.
Proof. apply bv_eq. reflexivity. Qed.

Local Definition illegal_zero_decoder_state :=
  ST.register_set sail_r_misa rva20s64_misa ST.init_regstate.
Local Definition illegal_zero_decoder_run :=
  run_sail 32 (with_registers reject_effects)
    (Sail.ext_decode_compressed scalar_exact_illegal_zero_half) illegal_zero_decoder_state.
Local Definition illegal_zero_decoder_trace :=
  match illegal_zero_decoder_run with inl (_,_,tr) => tr | inr _ => [] end.

Local Lemma illegal_zero_decoder_fixture :
  illegal_zero_decoder_run =
    inl (ST.C_ILLEGAL scalar_exact_illegal_zero_half, illegal_zero_decoder_state,
      illegal_zero_decoder_trace).
Proof. vm_compute. reflexivity. Qed.

Local Definition illegal_zero_read_is_misa (e : SI.iEvent (fun _ => ST.exception)) : Prop :=
  match e with SI.IEvent (SI.RegRead r _) _ => r = sail_r_misa | _ => False end.

Local Lemma illegal_zero_decoder_reads_only_misa :
  Forall illegal_zero_read_is_misa illegal_zero_decoder_trace.
Proof. vm_compute. repeat constructor. Qed.

Theorem sail_decode_exact_illegal_zero_configured s :
  ST.register_lookup sail_r_misa s = rva20s64_misa ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed scalar_exact_illegal_zero_half) s
    (ST.C_ILLEGAL scalar_exact_illegal_zero_half) s tr.
Proof.
  intro Hmisa. exists illegal_zero_decoder_trace.
  eapply replay_register_reads.
  - exact (run_sail_sound _ _ _ _ _ _ _ illegal_zero_decoder_fixture).
  - eapply Forall_impl; [|apply illegal_zero_decoder_reads_only_misa].
    intros [T oc ans] Hread. destruct oc; cbn in *; try contradiction.
    rewrite Hread. unfold illegal_zero_decoder_state.
    now rewrite register_lookup_set_same, Hmisa.
Qed.

Theorem scalar_exact_board_illegal_from_matched_fetch_with_controls `{FloatOps}
    sys h s step_no (len : Z) (raw : word32) (ins : option Instr) fetch_result txns tlb' ic fetched tf :
  let board := sail_rva20s64_board_config 0x80000000 in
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
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h sampled rom ram txns
    (FetchOk len raw ins tlb' ic) fetch_result
    tlb' fetched tf ->
  (forall td,
    R_hart (set_icache (set_tlb h tlb') ic)
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) len)) ->
    ST.register_lookup sail_r_misa fetched = rva20s64_misa ->
    ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
    sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) td ->
    sail_run handle (Sail.fetch tt) (sampled, mem) fetch_result (fetched, mem) tf ->
    exists info tb,
      ST.instr_info_instbits info = raw /\
      sail_run handle (Sail.run_hart_active step_no)
        (sampled, mem) (ST.Step_Execute (ST.Illegal_Instruction tt, info))
        (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) len), mem) tb) ->
  (fetch_instr_direct cfg h txns (FetchOk len raw ins tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun result event => (result, event)) cfg irqs mtime h (outcome, HBus txns) htrap) ->
  Forall scalar_ram_load_store_success txns ->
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
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime ram rom s_irq sampled handle mem bus cs priv exc exception fva
    code ctx outcome delegated vec target_priv htrap sys_final Hboundary Hwait Hnone Hmatch
    Hactive_opcode Hsource_step Htrace_success HEPC Hsd Hmachine Hvec.
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hhart0.
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hbuffer.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hrel.
  pose proof (scalar_exact_boundary_devices _ _ _ _ Hboundary) as Hdev.
  pose proof (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) as Hsoftware.
  pose proof (scalar_exact_boundary_reservation _ _ _ _ Hboundary) as Hreservation.
  pose proof (scalar_exact_boundary_mhartid _ _ _ _ Hboundary) as Hmhartid.
  pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hcontrols.
  pose proof (scalar_exact_boundary_clock _ _ _ _ Hboundary) as Hzero.
  pose proof (scalar_exact_boundary_misa _ _ _ _ Hboundary) as Hsource_misa.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa; reflexivity).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  assert (Hmisa_fetched : ST.register_lookup sail_r_misa fetched = rva20s64_misa).
  { rewrite (Hframe sail_r_misa) by discriminate. unfold sampled, s_irq.
    now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. }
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
  { rewrite Hbody_lookup by (reflexivity || discriminate).
    exact (proj1 (scalar_board_clock_filter_bits_clear s target_priv Hzero)). }
  destruct (Hactive_opcode td Hbody Hmisa_fetched Hlanding Hdispatch Hfetch)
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
    - apply LabeledBoundaryBus. now apply Hsource_step.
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
    exact (scalar_sail_board_ram_trace_routes 0x80000000). }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final htrap final).
  { exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s
      htrap final ram trace Hschedule Hmacro (R_hart_sbuf_nil _ _ Hfinal) Hfinal Hdevices_final Hcache_final
      Hcontrols_final Hmip_final). }
  assert (Hreserve_frame : ST.register_lookup sail_reservation_addr_reg final =
      ST.register_lookup sail_reservation_addr_reg s).
  { unfold final.
    rewrite Hhandler_state, scalar_trap_macro_lookup_other by reflexivity.
    transitivity (ST.register_lookup sail_reservation_addr_reg body).
    - destruct delegated;
        [apply supervisor_sync_store_state_frame | apply sync_write_state_frame]; discriminate.
    - apply Hbody_lookup; reflexivity || discriminate. }
  assert (Hreserve_source : hart_reservation htrap = hart_reservation h).
  { unfold htrap, apply_trap, take_trap. cbn beta zeta. destruct (_ && _); reflexivity. }
  assert (Hreserve_final : R_sail_reservation (hart_reservation htrap) final).
  { unfold R_sail_reservation in *. now rewrite Hreserve_frame, Hreserve_source. }
  assert (Hfinal_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
  { unfold final. rewrite Hhandler_state, scalar_trap_macro_lookup_other by reflexivity.
    destruct delegated;
      [rewrite supervisor_sync_store_state_frame by discriminate |
       rewrite sync_write_state_frame by discriminate];
      rewrite Hbody_lookup by (reflexivity || discriminate); exact Hmhartid. }
  exists final, trace. split; [exact Hsource_macro|]. split; [exact Hmacro|].
  split; [exact Houtcome|]. split.
  { exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hexecution Hcontrols_final). }
  split; [|exact Hcontrols_final].
  constructor.
  - intros hid Hhid.
    change (<[0%nat := htrap]> (sys_harts sys) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle.
  - change (<[0%nat := htrap]> (sys_harts sys) !! 0%nat = Some htrap). apply lookup_insert_eq.
  - exact (R_hart_sbuf_nil _ _ Hfinal).
  - exact Hfinal.
  - exact Hdevices_final.
  - exact Hcache_final.
  - eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hcontrols_final.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; simpl; tauto.
  - exact Hmip_final.
  - apply R_wfi_boundary_active. unfold htrap, apply_trap, take_trap.
    cbn beta zeta. destruct (_ && _); reflexivity.
  - exact Hreserve_final.
  - exact (scalar_board_clock_filters_preserved s final Hcontrols_final Hzero).
  - exact (scalar_board_silent_schedule_preserves_misa board sys sys_final Hschedule Hsource_misa).
  - exact Hfinal_mhartid.
Qed.

Theorem scalar_exact_board_illegal_from_matched_fetch `{FloatOps}
    sys h s step_no (len : Z) (raw : word32) (ins : option Instr) fetch_result txns tlb' ic fetched tf :
  let board := sail_rva20s64_board_config 0x80000000 in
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
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h sampled rom ram txns
    (FetchOk len raw ins tlb' ic) fetch_result
    tlb' fetched tf ->
  (forall td,
    R_hart (set_icache (set_tlb h tlb') ic)
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) len)) ->
    ST.register_lookup sail_r_misa fetched = rva20s64_misa ->
    ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
    sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) td ->
    sail_run handle (Sail.fetch tt) (sampled, mem) fetch_result (fetched, mem) tf ->
    exists info tb,
      ST.instr_info_instbits info = raw /\
      sail_run handle (Sail.run_hart_active step_no)
        (sampled, mem) (ST.Step_Execute (ST.Illegal_Instruction tt, info))
        (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) len), mem) tb) ->
  (fetch_instr_direct cfg h txns (FetchOk len raw ins tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun result event => (result, event)) cfg irqs mtime h (outcome, HBus txns) htrap) ->
  Forall scalar_ram_load_store_success txns ->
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
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.
Proof.
  intros board cfg irqs mtime ram rom s_irq sampled handle mem bus cs priv exc exception fva
    code ctx outcome delegated vec target_priv htrap sys_final Hboundary Hwait Hnone Hmatch
    Hactive_opcode Hsource_step Htrace_success HEPC Hsd Hmachine Hvec.
  destruct (scalar_exact_board_illegal_from_matched_fetch_with_controls sys h s step_no
    len raw ins fetch_result txns tlb' ic fetched tf Hboundary Hwait Hnone Hmatch
    Hactive_opcode Hsource_step Htrace_success HEPC Hsd Hmachine Hvec)
    as (final & trace & Hsource & Hrun & Hobserve & Hclock & Hnext & _).
  exists final, trace.
  exact (conj Hsource (conj Hrun (conj Hobserve (conj Hclock Hnext)))).
Qed.

Theorem scalar_exact_board_illegal_zero_from_matched_fetch `{FloatOps}
    sys h s step_no txns tlb' ic fetched tf :
  let board := sail_rva20s64_board_config 0x80000000 in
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
  let cs := hart_csr h in
  let priv := hart_priv h in
  let exc := ExcIllegalInstr in
  let exception := ST.E_Illegal_Instr tt in
  let raw := illegal_zero_word in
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
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h sampled rom ram txns
    (FetchOk 2 raw None tlb' ic) (ST.F_RVC scalar_exact_illegal_zero_half)
    tlb' fetched tf ->
  Forall scalar_ram_load_store_success txns ->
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
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.
Proof.
  intros board cfg irqs mtime ram rom s_irq sampled handle mem bus cs priv exc exception raw fva
    code ctx outcome delegated vec target_priv htrap sys_final Hboundary Hwait Hnone Hmatch
    Htrace_success Hepc Hsd Hmachine Hvec.
  refine (scalar_exact_board_illegal_from_matched_fetch sys h s step_no 2 raw None
    (ST.F_RVC scalar_exact_illegal_zero_half) txns tlb' ic fetched tf Hboundary Hwait Hnone Hmatch
    _ _ Htrace_success Hepc Hsd Hmachine Hvec).
  - intros td Hbody Hmisa Hlanding Hdispatch Hfetch.
    assert (HC : sail_misa_c_enabled fetched).
    { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa fetched) = Z_to_bv 1 1).
      rewrite Hmisa. apply bv_eq. reflexivity. }
    assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
    { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
    destruct (sail_scalar_active_compressed_illegal board mem sampled fetched step_no
      scalar_exact_illegal_zero_half td [] tf HC
      (sail_decode_exact_illegal_zero_configured fetched Hmisa)
      Hdispatch Hreenter Hfetch Hlanding) as (tb & Hactive).
    exists (active_rvc_redirect_info scalar_exact_illegal_zero_half sampled
      (ST.C_ILLEGAL scalar_exact_illegal_zero_half) (ST.C_ILLEGAL scalar_exact_illegal_zero_half) false), tb.
    split; [reflexivity|exact Hactive].
  - intro Hsource. eapply StepUsing_IllegalInstr; eassumption.
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_illegal_zero_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  exists fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_RVC scalar_exact_illegal_zero_half)
      (fetched, mem) trace.

Theorem scalar_exact_board_illegal_zero_round `{FloatOps} initial_ram disk sectors i sys h s :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_illegal_zero_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hdispatch & actual_fetched & actual_trace & Hactual).
  assert (Hwait : hart_wait h = false).
  { exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive). }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hpmp & Haligned & Hepc & Hsd & Hmachine & Hvec & _).
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hpmp Hcoherent Haligned)
    as (txns & source & result & tlb & fetched & canonical & Htrace & Hmatch).
  pose proof Hmatch as (Hsource & Hbus & Hagree & Hcanonical & _).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcanonical Hactual) as (Hresult & _ & _).
  subst result.
  inversion Hagree; subst.
  rewrite scalar_exact_illegal_zero_source_decode in Hmatch, Hsource.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 2 illegal_zero_word None tlb ic
    (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus) as [Hicache _].
  destruct (scalar_exact_board_illegal_zero_from_matched_fetch sys h s
    (input_step_no i) txns tlb ic fetched canonical Hboundary Hwait Hnone Hmatch Htrace
    Hepc Hsd (fun _ => Hmachine) (Hvec (exception_code ExcIllegalInstr)))
    as (final & trace & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
  set (h' := apply_trap (set_icache (set_tlb h tlb) ic) false
    (exception_code ExcIllegalInstr) (zext64 illegal_zero_word)).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', apply_trap, take_trap. cbn beta zeta. destruct (_ && _); exact Hicache.
Qed.
