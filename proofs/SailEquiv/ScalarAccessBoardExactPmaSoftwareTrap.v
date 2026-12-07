(** * Software traps at the exact-PMA board boundary *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv MemComposition StoreBuffer
  ClockBridge PCBridge FenceEquiv PrivEquiv_MretSretMacro LrScEquiv WfiBoundary
  SeqMacroOutcome BoundaryOutcomeAgreement
  TrapEquivEntry TrapEquivSupervisor EcallEbreakEquiv EcallEbreakEquiv_TrapDispatch
  EcallEbreakEquiv_ActiveMacro IrqEquivTimerProfile IrqEquivUpdateFull SailIrqUpdate
  IrqEquivSourceMipBridge IrqEquivTrapBoundary SailBoardInputs SigEquiv
  BoardCurrentPcAlignment BoardTrapVectorModes BoardMstatusGvaPreservation
  BoardMstatusSdPreservation ScalarMstatusModePreservation ActualResetRHart
  ScalarAccessBoardInitialBare ScalarAccessBoardBoundary ScalarAccessBoardMisaProfile
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile ScalarAccessBoardReservationProfile
  ScalarAccessBoardFetchReplay ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessBoardSoftwareMip
  ScalarAccessBoardCachePostlude ScalarAccessBoardBoundaryComposition
  DirectTranslationBisim ScalarAccessDirectTranslationCache ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessMacroObservation ScalarAccessSampledNoIrq ScalarAccessUpdateMip
  ScalarAccessAlignedLoadFrameMacro ActiveOpImm ScalarAccessActiveLoad ScalarAccessRetiredMacro
  ScalarAccessTrappedMacro ScalarAccessTrapHandler ScalarAccessSupervisorTrap
  ScalarAccessMachineTrapState ScalarAccessSupervisorTrapState
  ScalarAccessOrdinaryTrapHandler ScalarAccessOrdinaryTrapBoardFrame
  ScalarAccessPmaRangeComposition ScalarAccessFetchDataFrame
  EcallEbreakEquiv_CDecode EcallEbreakEquiv_RvcActiveMacro ScalarAccessRvcControlDecode JumpAlignment
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchCoherence ICacheBoundary
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessOrdinaryTrapState SailRunDeterminism MacroSchedule IrqEquivActive.
From RocqVMProofs.SailEquiv Require ScalarAccessBoardDispatchEcall
  ScalarAccessBoardAmoMisaligned ScalarAccessBoardExactPmaAlignedLoadPmpTrap.
From RocqVMProofs.SailEquiv Require FloatEquiv_CmpClass Sv39Equiv SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Module Ecall := ScalarAccessBoardDispatchEcall.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Lemma scalar_exact_ecall_postlude board mem h_read body :
  let priv := hart_priv h_read in
  let cs := hart_csr h_read in
  let exc := Ecall.ecall_exc priv in
  let code := exception_code exc in
  let ctx := ecall_ctx (sail_privilege_of priv) in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target_priv := if delegated then ST.Supervisor else ST.Machine in
  let htrap := apply_trap h_read false code (Z_to_bv 64 0) in
  R_hart h_read body ->
  hart_wait h_read = false ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
    (MachineWord.N_to_word 1 1) = true ->
  legalize_epc (hart_pc h_read) = hart_pc h_read ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) body)
    target_priv = ('b"0") ->
  exists handler trace,
    sail_run (sail_scalar_physical_effects board) (Sail.handle_exception ctx)
      (body, mem) tt (handler, mem) trace /\
    handler = put_sail_nextpc
      (if delegated then supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)
       else sync_write_state body (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0))
      (hart_pc htrap) /\
    ST.register_lookup SailPostlude.sail_hart_state_reg handler = ST.HART_ACTIVE tt /\
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg handler = None /\
    R_hart htrap (tick_clock_state (interrupt_try_step_state handler)).
Proof.
  intros priv cs exc code ctx delegated vec target_priv htrap
    Hbody Hwait HS_body Hepc Hsd Hmachine Hmode_vec Hclock_body.
  assert (Hcode_range : 0 <= code < 64) by exact (Ecall.ecall_code_range priv).
  pose proof (R_hart_machine_csrs h_read body Hbody) as Hmcsrs.
  pose proof (R_hart_supervisor_csrs h_read body Hbody) as Hscsrs.
  pose proof (R_hart_privilege h_read body Hbody) as Hpriv.
  change (ST.register_lookup sail_priv_reg body = sail_privilege_of priv) in Hpriv.
  pose proof (R_hart_active h_read body Hbody Hwait) as Hactive_body.
  pose proof (R_hart_no_trigger_index h_read body Hbody) as Htrigger_body.
  set (raw_handler := if delegated
    then supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)
    else sync_write_state body (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)).
  assert (Htvec : Sail.tvec_addr
    (if delegated then ST.register_lookup sail_stvec_reg body else ST.register_lookup sail_mtvec_reg body)
    (Z_to_bv 64 code) = Some (hart_pc htrap)).
  { assert (Htarget : hart_pc htrap = trap_vector_pc vec false code).
    { unfold htrap, apply_trap, take_trap, vec, delegated. cbn beta zeta.
      destruct (_ && _); reflexivity. }
    rewrite Htarget.
    destruct delegated; unfold vec in *.
    - unfold sail_stvec_reg. rewrite (R_sc_stvec _ _ Hscsrs).
      destruct Hmode_vec as [Hd | Hv].
      + apply tvec_addr_sync_direct_agrees. now rewrite TrapEquivEntry.get_Mtvec_Mode_extract.
      + apply tvec_addr_sync_vectored_agrees.
        * now rewrite TrapEquivEntry.get_Mtvec_Mode_extract.
        * unfold code, exc. destruct priv; vm_compute; reflexivity.
    - unfold sail_mtvec_reg. rewrite (R_mc_mtvec _ _ Hmcsrs).
      destruct Hmode_vec as [Hd | Hv].
      + apply tvec_addr_sync_direct_agrees. now rewrite TrapEquivEntry.get_Mtvec_Mode_extract.
      + apply tvec_addr_sync_vectored_agrees.
        * now rewrite TrapEquivEntry.get_Mtvec_Mode_extract.
        * unfold code, exc. destruct priv; vm_compute; reflexivity. }
  destruct (Ecall.ecall_exception_handler_runs body priv (csr_medeleg cs) (sail_pc body) (hart_pc htrap)
    Hpriv HS_body (R_mc_medeleg _ _ Hmcsrs) Htvec) as (th & Hhandler).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hhandler) as Hphysical.
  destruct (scalar_handle_exception_from_handler board mem body raw_handler priv ctx
    (hart_pc htrap) th Hpriv Hphysical) as (trace & Hrun).
  exists (put_sail_nextpc raw_handler (hart_pc htrap)), trace.
  split; [exact Hrun|]. split; [reflexivity|].
  destruct delegated eqn:Hselection.
  - unfold raw_handler. unfold delegated in Hselection.
    apply andb_true_iff in Hselection as [Hnotm Hdeleg].
    apply negb_true_iff in Hnotm. apply bool_decide_eq_false_1 in Hnotm.
    destruct (Ecall.ecall_supervisor_trap_state h_read body code Hbody Hcode_range Hnotm Hdeleg Hepc Hsd)
      as (HP & HMS & Hcause & Hepc' & Hval).
    split.
    { unfold put_sail_nextpc. rewrite register_lookup_set_other,
        supervisor_sync_store_state_frame by (reflexivity || discriminate). exact Hactive_body. }
    split.
    { unfold put_sail_nextpc. rewrite register_lookup_set_other,
        supervisor_sync_store_state_frame by (reflexivity || discriminate). exact Htrigger_body. }
    eapply (scalar_supervisor_trap_clock_R_hart h_read body _ code (Z_to_bv 64 0)
      Hbody Hwait Hnotm Hdeleg eq_refl HP HMS Hcause Hepc' Hval).
    unfold interrupt_try_step_state, put_sail_pc, put_sail_nextpc.
    rewrite !SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
    rewrite !register_lookup_set_other by reflexivity.
    assert (Hpriv_handler : ST.register_lookup sail_priv_reg
      (supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)) = ST.Supervisor).
    { unfold supervisor_sync_store_state, sail_priv_reg. cbn beta zeta. apply register_lookup_set_same. }
    change (Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg)
        (supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)))
      (ST.register_lookup sail_priv_reg
        (supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0))) = ('b"0")).
    rewrite Hpriv_handler, supervisor_sync_store_state_frame by discriminate.
    exact Hclock_body.
  - unfold raw_handler.
    destruct (Hmachine eq_refl) as [Hmpv Hgva].
    destruct (Ecall.ecall_machine_trap_state h_read body code Hbody Hcode_range Hselection Hepc Hsd Hmpv Hgva)
      as (HP & HMS & Hcause & Hepc' & Hval).
    split.
    { unfold put_sail_nextpc. rewrite register_lookup_set_other, sync_write_state_frame
        by (reflexivity || discriminate). exact Hactive_body. }
    split.
    { unfold put_sail_nextpc. rewrite register_lookup_set_other, sync_write_state_frame
        by (reflexivity || discriminate). exact Htrigger_body. }
    eapply (scalar_machine_trap_clock_R_hart h_read body _ code (Z_to_bv 64 0)
      Hbody Hwait Hselection eq_refl HP HMS Hcause Hepc' Hval).
    unfold interrupt_try_step_state, put_sail_pc, put_sail_nextpc.
    rewrite !SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
    rewrite !register_lookup_set_other by reflexivity.
    rewrite sync_write_state_frame by discriminate.
    change (Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) body)
      (ST.register_lookup sail_priv_reg_eb (sync_write_state body (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)))
      = ('b"0")).
    rewrite sync_write_state_priv. exact Hclock_body.
Qed.

(** The two breakpoint encodings have the same exception but different
    actual fetch and dispatch paths. *)
Inductive scalar_exact_software_trap :=
| ScalarExactEcall
| ScalarExactEbreak
| ScalarExactCEbreak.

Local Definition trap_fetch kind : ST.FetchResult :=
  match kind with
  | ScalarExactEcall => ST.F_Base (sync_instruction_word MachineEcall)
  | ScalarExactEbreak => ST.F_Base (sync_instruction_word MachineEbreak)
  | ScalarExactCEbreak => ST.F_RVC c_ebreak_half
  end.

Local Definition trap_len kind : Z :=
  match kind with ScalarExactCEbreak => 2 | _ => 4 end.

Local Definition trap_raw kind : word32 :=
  match kind with
  | ScalarExactEcall => sync_instruction_word MachineEcall
  | ScalarExactEbreak => sync_instruction_word MachineEbreak
  | ScalarExactCEbreak => BitOps.zext32 c_ebreak_half
  end.

Local Definition trap_source kind : Instr :=
  match kind with ScalarExactEcall => I_ECall | _ => I_EBreak end.

Local Definition trap_exc kind h : Exception :=
  match kind with ScalarExactEcall => Ecall.ecall_exc (hart_priv h) | _ => ExcBreakpoint end.

Local Definition trap_value kind h : word64 :=
  match kind with ScalarExactEcall => Z_to_bv 64 0 | _ => hart_pc h end.

Local Definition trap_context kind h : ST.ExceptionContext :=
  match kind with
  | ScalarExactEcall => ecall_ctx (sail_privilege_of (hart_priv h))
  | _ => scalar_address_exception_context (ST.E_Breakpoint ST.Brk_Software) (hart_pc h)
  end.

Local Lemma trap_context_matches_outcome kind h :
  sail_exception_outcome (trap_context kind h) =
  HTrap false (exception_code (trap_exc kind h)) (trap_value kind h).
Proof.
  destruct kind.
  - change (sail_exception_outcome (ecall_ctx (sail_privilege_of (hart_priv h))) =
      HTrap false (exception_code (Ecall.ecall_exc (hart_priv h))) (Z_to_bv 64 0)).
    assert (Hzero : Sail.zeros' 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
    generalize (hart_priv h). intros priv.
    destruct priv;
      cbv [sail_exception_outcome ecall_ctx ecall_type sail_privilege_of Ecall.ecall_exc
        ST.ExceptionContext_trap ST.ExceptionContext_excinfo Sail.xtval_exception_value Sail.tval
        Sail.exceptionType_bits_forwards exception_code];
      rewrite Hzero; reflexivity.
  - exact (scalar_address_exception_outcome _ _ _ ScalarSoftwareBreakpoint).
  - exact (scalar_address_exception_outcome _ _ _ ScalarSoftwareBreakpoint).
Qed.

Local Lemma scalar_exact_board_software_trap_finalize_from_active `{FloatOps}
    ram_size sys h h_body s s_irq body step_no kind info ti tb :
  let board := sail_rva20s64_board_config ram_size in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let cs := hart_csr h_body in
  let priv := hart_priv h_body in
  let code := exception_code (trap_exc kind h_body) in
  let va := trap_value kind h_body in
  let ctx := trap_context kind h_body in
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
  { destruct kind.
    - exact (scalar_exact_ecall_postlude board mem h_body body
        Hbody Hwait HS Hepc Hsd Hmachine Hvec Hclock).
    - exact (scalar_address_exception_postlude_agrees board mem h_body body
        ExcBreakpoint (ST.E_Breakpoint ST.Brk_Software) (hart_pc h_body)
        ScalarSoftwareBreakpoint Hbody Hwait HS Hepc Hsd Hmachine Hvec Hclock).
    - exact (scalar_address_exception_postlude_agrees board mem h_body body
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
    exact (f_equal (@Some HartOutcome) (trap_context_matches_outcome kind h_body)). }
  destruct (ScalarAccessBoardExactPmaAlignedLoadPmpTrap.scalar_ordinary_trap_source_frame h_body code va) as (Htlb & Hres & Hsw & Hstce & Hactive_source).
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

Local Definition trap_execute_head kind : ST.instruction :=
  match kind with ScalarExactEcall => ST.ECALL tt | _ => ST.EBREAK tt end.

Local Lemma scalar_exact_execute_software_trap h body mem kind :
  R_hart h body ->
  exists te, sail_run handle (Sail.execute (trap_execute_head kind))
    (body, mem) (ST.Trap (ST.register_lookup sail_priv_reg body,
      trap_context kind h, sail_pc body)) (body, mem) te.
Proof.
  intros Hbody.
  pose proof (R_hart_privilege h body Hbody) as Hpriv.
  change (ST.register_lookup sail_priv_reg_eb body = sail_privilege_of (hart_priv h)) in Hpriv.
  assert (Hpc : sail_pc body = hart_pc h) by (symmetry; exact (R_hart_pc _ _ Hbody)).
  destruct kind.
  - destruct (sail_execute_ECALL_runs body _ Hpriv) as (te & Hexec).
    change (ST.register_lookup sail_pc_reg body) with (sail_pc body) in Hexec.
    rewrite <- Hpriv in Hexec at 1.
    exists te. exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical _ _ _ _ _ _ _ _ Hexec).
  - assert (Hctx : ebreak_ctx (sail_privilege_of (hart_priv h)) (sail_pc body) =
        trap_context ScalarExactEbreak h).
    { rewrite Hpc. destruct (hart_priv h); reflexivity. }
    destruct (sail_execute_EBREAK_runs body _ Hpriv) as (te & Hexec).
    change (ST.register_lookup sail_pc_reg body) with (sail_pc body) in Hexec.
    rewrite Hctx, <- Hpriv in Hexec.
    exists te. exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical _ _ _ _ _ _ _ _ Hexec).
  - assert (Hctx : ebreak_ctx (sail_privilege_of (hart_priv h)) (sail_pc body) =
        trap_context ScalarExactCEbreak h).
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

Theorem scalar_exact_board_software_trap_from_matched_fetch_with_controls `{FloatOps}
    sys h s step_no kind txns tlb ic fetched tf :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := board_memory sys in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let code := exception_code (trap_exc kind h) in
  let va := trap_value kind h in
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
    (FetchOk (trap_len kind) (trap_raw kind) (Some (trap_source kind)) tlb ic)
    (trap_fetch kind) tlb fetched tf ->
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
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) (trap_len kind))).
  destruct (scalar_fetch_data_hart_frame_at (trap_len kind) h s_irq fetched body tlb ic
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
  destruct (scalar_exact_execute_software_trap h_read body mem kind Hbody) as (te & Hexec).
  assert (Hactive : exists info tb, sail_run handle (Sail.run_hart_active step_no)
    (sampled, mem)
    (ST.Step_Execute (ST.Trap (ST.register_lookup sail_priv_reg body,
      trap_context kind h_read, sail_pc body), info)) (body, mem) tb).
  { destruct kind.
    - exact (scalar_exact_software_trap_base_active mem sampled fetched step_no MachineEcall
        (ST.Trap (ST.register_lookup sail_priv_reg body,
          trap_context ScalarExactEcall h_read, sail_pc body))
        td tf te Hdispatch Hfetch Hlanding I Hexec).
    - exact (scalar_exact_software_trap_base_active mem sampled fetched step_no MachineEbreak
        (ST.Trap (ST.register_lookup sail_priv_reg body,
          trap_context ScalarExactEbreak h_read, sail_pc body))
        td tf te Hdispatch Hfetch Hlanding I Hexec).
    - assert (Hmisa_fetched : ST.register_lookup sail_r_misa fetched = rva20s64_misa).
      { rewrite (Hframe sail_r_misa) by discriminate. unfold sampled, s_irq.
        now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
          by reflexivity. }
      assert (HC : sail_misa_c_enabled fetched).
      { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa fetched) = Z_to_bv 1 1).
        rewrite Hmisa_fetched. apply bv_eq. reflexivity. }
      assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
        (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
      { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
      exact (rvc_control_run_hart_active board mem sampled fetched step_no c_ebreak_half
        c_ebreak_instruction c_ebreak_redirected _ body false td [] tf te
        HC (sail_decode_c_ebreak_configured fetched Hmisa_fetched)
        c_ebreak_execute_redirects Hdispatch Hreenter Hfetch Hlanding Hexec). }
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
      destruct kind.
      + exact (@StepUsing_ECall _ translate_addr_direct (HartOutcome * HartEvent)%type
          (fun result event => (result, event)) cfg irqs mtime h txns 4
          (sync_instruction_word MachineEcall) tlb ic Hwait Hnone Hsource).
      + exact (@StepUsing_EBreak _ translate_addr_direct (HartOutcome * HartEvent)%type
          (fun result event => (result, event)) cfg irqs mtime h txns 4
          (sync_instruction_word MachineEbreak) tlb ic Hwait Hnone Hsource).
      + exact (@StepUsing_EBreak _ translate_addr_direct (HartOutcome * HartEvent)%type
          (fun result event => (result, event)) cfg irqs mtime h txns 2
          (BitOps.zext32 c_ebreak_half) tlb ic Hwait Hnone Hsource).
    - exact Hbus.
    - rewrite Hempty. constructor. }
  pose proof (scalar_successful_ram_transactions_routable board txns ram ram Htrace Hbus) as Hrequests.
  pose proof (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000
    (scalar_sail_board_ram_trace_routes _) sys h htrap
    (mkHartMacroObservation (HTrap false code va) txns) ram
    Hsingle Hhart0 Hrequests Hsource_macro) as Hschedule.
  assert (Hcode : exception_code (trap_exc kind h_read) = code) by (destruct kind; reflexivity).
  assert (Hva : trap_value kind h_read = va) by (destruct kind; reflexivity).
  destruct (scalar_exact_board_software_trap_finalize_from_active 0x80000000 sys h h_read s
    s_irq body step_no kind info ti tb Hboundary Hbody_mhartid Hbody Hwait Hbody_dev Hbody_mip
    Hbody_cache Hbody_controls Hbody_res HS_body Hepc Hsd
    ltac:(change ((negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs)
       (Z.to_N (exception_code (trap_exc kind h_read))))%bool = false ->
       bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false);
       rewrite Hcode; exact Hmachine)
    ltac:(change (let selected := (negb (bool_decide (priv = PrivM)) &&
       bv_bit (csr_medeleg cs) (Z.to_N (exception_code (trap_exc kind h_read))))%bool in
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

Theorem scalar_exact_board_software_trap_from_matched_fetch `{FloatOps}
    sys h s step_no kind txns tlb ic fetched tf :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := board_memory sys in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let code := exception_code (trap_exc kind h) in
  let va := trap_value kind h in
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
    (FetchOk (trap_len kind) (trap_raw kind) (Some (trap_source kind)) tlb ic)
    (trap_fetch kind) tlb fetched tf ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code va) txns) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.
Proof.
  intros irqs mtime ram mem sampled bus cs priv code va h_read htrap sys_final delegated vec
    Hboundary Hwait Hnone Hepc Hsd Hmachine Hvec Hmatch Htrace.
  destruct (scalar_exact_board_software_trap_from_matched_fetch_with_controls sys h s step_no
    kind txns tlb ic fetched tf Hboundary Hwait Hnone Hepc Hsd Hmachine Hvec Hmatch Htrace)
    as (final & trace & Hsource & Hrun & Hobserved & Hclock & Hexact & _).
  exists final, trace. exact (conj Hsource (conj Hrun (conj Hobserved (conj Hclock Hexact)))).
Qed.

Definition scalar_exact_board_software_trap_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  exists kind fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (trap_fetch kind) (fetched, mem) trace.

Theorem scalar_exact_board_software_trap_round `{FloatOps} initial_ram disk sectors i sys h s :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_software_trap_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hdispatch & kind & actual_fetched & actual_trace & Hactual).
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
  assert (Hsource_eq : exists ic, source =
    FetchOk (trap_len kind) (trap_raw kind) (Some (trap_source kind)) tlb ic).
  { destruct kind; inversion Hagree; subst; eexists; reflexivity. }
  destruct Hsource_eq as (ic & ->).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns (trap_len kind) (trap_raw kind) (Some (trap_source kind)) tlb ic
    (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus) as [Hicache _].
  destruct (scalar_exact_board_software_trap_from_matched_fetch sys h s (input_step_no i)
    kind txns tlb ic fetched canonical Hboundary Hwait Hnone Hepc Hsd
    (fun _ => Hmachine) (Hvec (exception_code (trap_exc kind h))) Hmatch Htrace)
    as (final & trace & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
  set (h' := apply_trap (set_icache (set_tlb h tlb) ic) false
    (exception_code (trap_exc kind h)) (trap_value kind h)).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', apply_trap, take_trap. cbn beta zeta. destruct (_ && _); exact Hicache.
Qed.
