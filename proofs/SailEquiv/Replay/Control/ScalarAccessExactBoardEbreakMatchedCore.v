(** Exact-board EBREAK from a matched fetch. *)
From Stdlib Require Import List ZArith Lia Relations.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchTotal.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailBoardInputs.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import StoreBuffer.
From RocqVMProofs.SailEquiv Require Import SailMacroOutcome.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import MachineRegisterEquiv.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import PCBridge.
From RocqVMProofs.SailEquiv Require Import FenceEquiv.
From RocqVMProofs.SailEquiv Require Import LrScEquiv.
From RocqVMProofs.SailEquiv Require Import WfiBoundary.
From RocqVMProofs.SailEquiv Require Import TrapEquivEntry.
From RocqVMProofs.SailEquiv Require Import TrapEquivSupervisor.
From RocqVMProofs.SailEquiv Require Import EcallEbreakEquiv.
From RocqVMProofs.SailEquiv Require Import EcallEbreakEquiv_TrapDispatch.
From RocqVMProofs.SailEquiv Require Import EcallEbreakEquiv_ActiveMacro.
From RocqVMProofs.SailEquiv Require Import IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require Import IrqEquivTrapBoundary.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import SailIrqUpdate.
From RocqVMProofs.SailEquiv Require Import IrqEquivSourceMipBridge.
From RocqVMProofs.SailEquiv Require Import IrqEquivActive.
From RocqVMProofs.SailEquiv Require Import SigEquiv.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockMisaProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSoftwareMip.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardCachePostlude.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardBoundaryComposition.
From RocqVMProofs.SailEquiv Require Import ScalarAccessDirectTranslationCache.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessMacroObservation.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSampledNoIrq.
From RocqVMProofs.SailEquiv Require Import ScalarAccessUpdateMip.
From RocqVMProofs.SailEquiv Require Import ActiveOpImm.
From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveLoad.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRetiredMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessTrappedMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessOrdinaryTrapHandler.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSupervisorTrap.
From RocqVMProofs.SailEquiv Require Import ScalarAccessOrdinaryTrapBoardFrame.
From RocqVMProofs.SailEquiv Require Import ScalarAccessOrdinaryTrapState.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPmaRangeComposition.
From RocqVMProofs.SailEquiv Require Import ScalarAccessFetchDataFrame.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardAmoMisaligned.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Definition trap_context (h : HartState) : ST.ExceptionContext :=
  scalar_address_exception_context (ST.E_Breakpoint ST.Brk_Software) (hart_pc h).

Local Lemma scalar_ordinary_trap_source_frame h code addr :
  let trapped := apply_trap h false code addr in
  hart_tlb trapped = hart_tlb h /\
  hart_reservation trapped = hart_reservation h /\
  csr_mip_sw (hart_csr trapped) = csr_mip_sw (hart_csr h) /\
  sstc_enabled (hart_csr trapped) = sstc_enabled (hart_csr h) /\
  hart_wait trapped = false.
Proof.
  unfold apply_trap, take_trap. cbn beta zeta.
  destruct (_ && _); repeat split; reflexivity.
Qed.

Local Lemma scalar_exact_board_ebreak_finalize_from_active `{FloatOps}
    ram_size sys h h_body s s_irq body step_no info ti tb :
  let board := sail_rva20s64_board_config ram_size in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let cs := hart_csr h_body in
  let priv := hart_priv h_body in
  let code := exception_code ExcBreakpoint in
  let va := hart_pc h_body in
  let ctx := trap_context h_body in
  let htrap := apply_trap h_body false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target := if delegated then ST.Supervisor else ST.Machine in
  R_scalar_exact_board_boundary ram_size sys h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0 ->
  R_hart h_body body ->
  hart_wait h_body = false ->
  R_sail_board_devices sys body ->
  scalar_mip_software_frame cs body ->
  R_scalar_direct_translation_cache (hart_tlb h_body) body ->
  scalar_board_controls_preserved s body ->
  R_sail_reservation (hart_reservation h_body) body ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) (MachineWord.N_to_word 1 1) = true ->
  legalize_epc (hart_pc h_body) = hart_pc h_body ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.run_hart_active step_no) (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body), info))
    (body, mem) tb ->
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys_final ->
  exists final trace,
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary ram_size sys_final htrap final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board ram handle mem cs priv code va ctx htrap sys_final delegated vec target Hboundary Hbody_mhartid
    Hbody Hwait Hdevices Hsoftware Hcache Hcontrols Hreservation HS Hepc Hsd Hmachine Hvec
    Hirq Hirq_active Hactive Hschedule.
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hstart_controls.
  pose proof (scalar_exact_boundary_clock _ _ _ _ Hboundary) as Hzero.
  pose proof (scalar_exact_boundary_misa _ _ _ _ Hboundary) as Hmisa.
  pose proof (scalar_board_clock_filters_preserved s body Hcontrols Hzero) as Hzero_body.
  pose proof (proj1 (scalar_board_clock_filter_bits_clear body target Hzero_body)) as Hclock.
  assert (Hpostlude : exists handler th,
    sail_run handle (Sail.handle_exception ctx) (body, mem) tt (handler, mem) th /\
    handler = put_sail_nextpc
      (if delegated then supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) va
       else sync_write_state body (sail_pc body) (Z_to_bv 6 code) va) (hart_pc htrap) /\
    ST.register_lookup SailPostlude.sail_hart_state_reg handler = ST.HART_ACTIVE tt /\
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg handler = None /\
    R_hart htrap (tick_clock_state (interrupt_try_step_state handler))).
  { exact (scalar_address_exception_postlude_agrees board mem h_body body
        ExcBreakpoint (ST.E_Breakpoint ST.Brk_Software) (hart_pc h_body)
        ScalarSoftwareBreakpoint Hbody Hwait HS Hepc Hsd Hmachine Hvec Hclock). }
  destruct Hpostlude as (handler & th & Hhandler & Hhandler_state & Hhandler_active & Htrigger & Hrelated).
  destruct (ScalarAccessBoardAmoMisaligned.scalar_amo_fault_dispatch board mem body handler ctx info th Hhandler)
    as [thandler Hhandler_dispatch].
  destruct (sail_macro_active_trap_from_handler handle step_no false s mem s_irq mem body mem
    handler mem (ST.register_lookup sail_priv_reg body) ctx (sail_pc body) info ti tb thandler
    (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hirq) Hirq_active
    (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hactive)
    (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hhandler_dispatch)
    Hhandler_active Htrigger) as [trace Hrun].
  set (final := tick_clock_state (interrupt_try_step_state handler)).
  change (R_hart htrap final) in Hrelated.
  assert (Hmacro : sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace).
  { unfold sail_macro_step in *. now apply ScalarAccessRetiredMacro.scalar_run_register_handler. }
  assert (Hobserved : sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va)).
  { refine (sail_scalar_macro_observes_active board step_no false (fun _ => true)
      s mem s_irq mem body mem final mem _ false ti tb trace _ Hirq Hirq_active Hactive Hmacro _).
    exact (f_equal (@Some HartOutcome) (scalar_address_exception_outcome _ _ _ ScalarSoftwareBreakpoint)). }
  destruct (scalar_ordinary_trap_source_frame h_body code va) as (Htlb & Hres & Hsw & Hstce & Hactive_source).
  destruct (scalar_address_trap_board_frame sys htrap ram body priv code va (hart_pc htrap)
    delegated Hdevices) as (Hfinal_dev & Hfinal_controls_body & Hfinal_tlb_body & Hfinal_mip_body).
  change (handler = put_sail_nextpc
    (if delegated then supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) va
     else sync_write_state body (sail_pc body) (Z_to_bv 6 code) va) (hart_pc htrap)) in Hhandler_state.
  rewrite <- Hhandler_state in Hfinal_dev, Hfinal_controls_body, Hfinal_tlb_body, Hfinal_mip_body.
  fold final in Hfinal_dev, Hfinal_controls_body, Hfinal_tlb_body, Hfinal_mip_body.
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin. exact (eq_trans (Hfinal_controls_body r Hin) (Hcontrols r Hin)). }
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb htrap) final).
  { change (hart_tlb htrap = hart_tlb h_body) in Htlb. rewrite Htlb.
    exact (scalar_direct_cache_lookup_frame (hart_tlb h_body) body final Hfinal_tlb_body Hcache). }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr htrap) final).
  { exact (scalar_software_mip_frame_congr cs (hart_csr htrap) body final Hsw Hstce Hfinal_mip_body Hsoftware). }
  assert (Hround : scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final).
  { apply scalar_board_clocked_macro_from_controls; [|exact Hfinal_controls].
    exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s htrap final ram
      trace Hschedule Hmacro (R_hart_sbuf_nil _ _ Hrelated) Hrelated Hfinal_dev Hfinal_cache
      Hfinal_controls Hfinal_mip). }
  assert (Hfinal_reservation : R_sail_reservation (hart_reservation htrap) final).
  { unfold R_sail_reservation in Hreservation |- *.
    change (hart_reservation htrap = hart_reservation h_body) in Hres.
    rewrite Hres. unfold final. rewrite Hhandler_state, scalar_trap_macro_lookup_other by reflexivity.
    destruct delegated;
      [rewrite supervisor_sync_store_state_frame by discriminate |
       rewrite sync_write_state_frame by discriminate]; exact Hreservation. }
  assert (Hfinal_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
  { unfold final. rewrite Hhandler_state, scalar_trap_macro_lookup_other by reflexivity.
    destruct delegated;
      [rewrite supervisor_sync_store_state_frame by discriminate |
       rewrite sync_write_state_frame by discriminate]; exact Hbody_mhartid. }
  exists final, trace. split; [exact Hmacro|]. split; [exact Hobserved|]. split; [exact Hround|].
  split; [|exact Hfinal_controls].
  constructor.
  - intros hid Hhid.
    change (<[0%nat := htrap]> (sys_harts sys) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle.
  - change (<[0%nat := htrap]> (sys_harts sys) !! 0%nat = Some htrap). apply lookup_insert_eq.
  - exact (R_hart_sbuf_nil _ _ Hrelated).
  - exact Hrelated.
  - exact Hfinal_dev.
  - exact Hfinal_cache.
  - eapply scalar_exact_board_sv39_controls_frame; [|exact Hstart_controls].
    intros r Hin. apply Hfinal_controls.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; simpl; tauto.
  - exact Hfinal_mip.
  - now apply R_wfi_boundary_active.
  - exact Hfinal_reservation.
  - exact (scalar_board_clock_filters_preserved s final Hfinal_controls Hzero).
  - exact (scalar_board_silent_schedule_preserves_misa board sys sys_final Hschedule Hmisa).
  - exact Hfinal_mhartid.
Qed.

Local Lemma scalar_exact_execute_software_trap h body mem :
  R_hart h body ->
  exists te, sail_run handle (Sail.execute (ST.EBREAK tt))
    (body, mem) (ST.Trap (ST.register_lookup sail_priv_reg body,
      trap_context h, sail_pc body)) (body, mem) te.
Proof.
  intros Hbody.
  pose proof (R_hart_privilege h body Hbody) as Hpriv.
  change (ST.register_lookup sail_priv_reg_eb body = sail_privilege_of (hart_priv h)) in Hpriv.
  assert (Hpc : sail_pc body = hart_pc h) by (symmetry; exact (R_hart_pc _ _ Hbody)).
  assert (Hctx : ebreak_ctx (sail_privilege_of (hart_priv h)) (sail_pc body) =
        trap_context h).
    { rewrite Hpc. destruct (hart_priv h); reflexivity. }
    destruct (sail_execute_EBREAK_runs body _ Hpriv) as (te & Hexec).
    change (ST.register_lookup sail_pc_reg body) with (sail_pc body) in Hexec.
    rewrite Hctx, <- Hpriv in Hexec.
    exists te. exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical _ _ _ _ _ _ _ _ Hexec).
Qed.

Local Lemma scalar_exact_software_trap_base_active mem sampled fetched step_no k result td tf te :
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) td ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base (sync_instruction_word k))
    (fetched, mem) tf ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  (match result with ST.ExecuteAs _ => False | _ => True end) ->
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  sail_run handle (Sail.execute (sync_instruction_ast k)) (body, mem) result (body, mem) te ->
  exists info tb,
    sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem) (ST.Step_Execute (result, info)) (body, mem) tb.
Proof.
  intros Hdispatch Hfetch Hlanding Hdirect body Hexec.
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hdecode : sail_run handle (Sail.ext_decode (sync_instruction_word k))
    (fetched, mem) (sync_instruction_ast k) (fetched, mem) []).
  { rewrite sail_decode_sync_instruction. constructor. }
  destruct (sail_run_hart_active_scalar_base handle
    ltac:(intros T e [regs memory]; reflexivity) ltac:(intros; reflexivity)
    ltac:(intros; reflexivity)
    sampled mem fetched mem fetched mem body mem step_no (sync_instruction_word k)
    (sync_instruction_ast k) false td [] tf [] te (outcome := result)
    Hdispatch Hreenter Hfetch Hdecode Hlanding Hdirect Hexec) as (tb & Hactive).
  eexists _, tb. exact Hactive.
Qed.

Theorem scalar_exact_board_ebreak_from_matched_fetch `{FloatOps}
    sys h s step_no txns tlb ic fetched tf :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := board_memory sys in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let code := exception_code ExcBreakpoint in
  let va := hart_pc h in
  let h_read := set_icache (set_tlb h tlb) ic in
  let htrap := apply_trap h_read false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) ram txns
    (FetchOk 4 (sync_instruction_word MachineEbreak) (Some I_EBreak) tlb ic)
    (ST.F_Base (sync_instruction_word MachineEbreak)) tlb fetched tf ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code va) txns) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    scalar_board_controls_preserved s final.
Proof.
  intros irqs mtime ram mem sampled bus cs priv code va h_read htrap sys_final delegated vec
    Hboundary Hwait Hnone Hepc Hsd Hmachine Hvec Hmatch Htrace.
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hhart0.
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hbuffer.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hrel.
  pose proof (scalar_exact_boundary_devices _ _ _ _ Hboundary) as Hdev.
  pose proof (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) as Hsoftware.
  pose proof (scalar_exact_boundary_reservation _ _ _ _ Hboundary) as Hreservation.
  pose proof (scalar_exact_boundary_mhartid _ _ _ _ Hboundary) as Hmhartid.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa; reflexivity).
  set (s_irq := sail_mip_before_callback s).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq))
    (MachineWord.N_to_word 1 1) = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime Hirq_rel HS_irq Hmip Hmask Hnone)
    as (td & Hdispatch).
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched body tlb ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & _ & Hbody_frame).
  assert (Hbody_lookup : forall r, r <> sail_tlb_reg -> r <> sail_nextpc_reg ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r body = ST.register_lookup r s).
  { intros r Htlb Hnext Hinc Hnot_mip. rewrite Hbody_frame by assumption.
    unfold s_irq. rewrite sample_retirement_lookup_other by exact Hinc.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hbody_cache : R_scalar_direct_translation_cache tlb body).
  { apply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hbody_controls : scalar_board_controls_preserved s body).
  { intros r Hin. unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hbody_lookup; reflexivity || discriminate. }
  assert (Hbody_dev : R_sail_board_devices sys body).
  { destruct Hdev as [[Hmsip Hcmp Htime] Hsig]. constructor.
    - constructor; rewrite Hbody_lookup by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !Hbody_lookup by (reflexivity || discriminate). }
  assert (Hbody_mip : scalar_mip_software_frame (hart_csr h_read) body).
  { apply (scalar_software_mip_frame_congr (hart_csr h) _ s_irq body); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw. rewrite Hbody_frame by discriminate.
      now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hbody_res : R_sail_reservation (hart_reservation h_read) body).
  { unfold R_sail_reservation in *. rewrite Hbody_lookup by (discriminate || reflexivity).
    exact Hreservation. }
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
    (MachineWord.N_to_word 1 1) = true).
  { now rewrite Hbody_lookup by (reflexivity || discriminate). }
  assert (Hbody_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0).
  { now rewrite Hbody_lookup by (reflexivity || discriminate). }
  destruct (scalar_exact_execute_software_trap h_read body mem Hbody) as (te & Hexec).
  assert (Hactive : exists info tb, sail_run handle (Sail.run_hart_active step_no)
    (sampled, mem)
    (ST.Step_Execute (ST.Trap (ST.register_lookup sail_priv_reg body,
      trap_context h_read, sail_pc body), info)) (body, mem) tb).
  { exact (scalar_exact_software_trap_base_active mem sampled fetched step_no MachineEbreak
        (ST.Trap (ST.register_lookup sail_priv_reg body,
          trap_context h_read, sail_pc body))
        td tf te Hdispatch Hfetch Hlanding I Hexec). }
  destruct Hactive as (info & tb & Hactive).
  assert (Hsource_macro : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus
    h ram (mkHartMacroObservation (HTrap false code va) txns) htrap ram).
  { assert (Hempty : hart_sbuf htrap = []).
    { unfold htrap. rewrite hart_sbuf_apply_trap. exact Hbuffer. }
    rewrite <- (IrqEquivActive.set_sbuf_nil_of_empty htrap Hempty) at 1.
    replace txns with (txns ++ map drain_txn (hart_sbuf htrap)) at 1
      by now rewrite Hempty, app_nil_r.
    eapply LabeledMacro with (event := HBus txns) (h1 := htrap) (b1 := ram).
    - exact Hbuffer.
    - apply LabeledBoundaryBus.
      exact (@StepUsing_EBreak _ translate_addr_direct (HartOutcome * HartEvent)%type
          (fun result event => (result, event)) cfg irqs mtime h txns 4
          (sync_instruction_word MachineEbreak) tlb ic Hwait Hnone Hsource).
    - exact Hbus.
    - rewrite Hempty. constructor. }
  pose proof (scalar_successful_ram_transactions_routable board txns ram ram Htrace Hbus) as Hrequests.
  pose proof (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000
    (scalar_sail_board_ram_trace_routes _) sys h htrap
    (mkHartMacroObservation (HTrap false code va) txns) ram
    Hsingle Hhart0 Hrequests Hsource_macro) as Hschedule.
  assert (Hcode : exception_code ExcBreakpoint = code) by reflexivity.
  assert (Hva : hart_pc h_read = va) by reflexivity.
  destruct (scalar_exact_board_ebreak_finalize_from_active 0x80000000 sys h h_read s
    s_irq body step_no info ti tb Hboundary Hbody_mhartid Hbody Hwait Hbody_dev Hbody_mip
    Hbody_cache Hbody_controls Hbody_res HS_body Hepc Hsd
    ltac:(change ((negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs)
       (Z.to_N (exception_code ExcBreakpoint)))%bool = false ->
       bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false);
       rewrite Hcode; exact Hmachine)
    ltac:(change (let selected := (negb (bool_decide (priv = PrivM)) &&
       bv_bit (csr_medeleg cs) (Z.to_N (exception_code ExcBreakpoint)))%bool in
       let v := if selected then csr_stvec cs else csr_mtvec cs in
       bv_extract 0 2 v = Z_to_bv 2 0 \/ bv_extract 0 2 v = Z_to_bv 2 1);
       cbv beta zeta; rewrite Hcode; exact Hvec)
    Hirq (R_hart_active h s_irq Hirq_rel Hwait) Hactive
    ltac:(cbv beta zeta; rewrite Hcode, Hva; exact Hschedule))
    as (final & trace & Hrun & Houtcome & Hround & Hexact & Hcontrols).
  rewrite Hcode, Hva in Houtcome, Hround, Hexact.
  exists final, trace. exact (conj Hsource_macro (conj Hrun
    (conj Houtcome (conj Hround (conj Hexact Hcontrols))))).
Qed.

