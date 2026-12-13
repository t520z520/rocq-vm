(** * Finalize a sampled ordinary trap and retain the complete board boundary *)
From Stdlib Require Import List ZArith Bool Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv ClockBridge PCBridge FenceEquiv BoundaryOutcomeAgreement
  IrqEquivTimerProfile SailBoardInputs ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule
  ScalarAccessBoardControls ScalarAccessBoardSoftwareMip ScalarAccessBoardCachePostlude ScalarAccessUpdateMip
  ScalarAccessDirectTranslationCache ScalarAccessSourceBoardMacro ScalarAccessMacroObservation
  ScalarAccessOrdinaryTrapHandler ScalarAccessOrdinaryTrapState ScalarAccessOrdinaryTrapBoardFrame
  ScalarAccessBoardAmoMisaligned ScalarAccessRetiredMacro ScalarAccessTrappedMacro
  ScalarAccessSupervisorTrap EcallEbreakEquiv EcallEbreakEquiv_TrapDispatch
  LrScEquiv WfiBoundary SailIrqUpdate IrqEquivSourceMipBridge IrqEquivTrapBoundary.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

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

(** This adapter applies after the instruction body returns an ordinary
    exception. Its source schedule may contain a data walk after fetch. *)
Theorem scalar_sail_board_ordinary_trap_finalize_from_active `{FloatOps}
    board sys h h_body s s_irq body step_no exc exception va info ti tb :
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let cs := hart_csr h_body in
  let priv := hart_priv h_body in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception va in
  let htrap := apply_trap h_body false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target := if delegated then ST.Supervisor else ST.Machine in
  scalar_address_exception exc exception ->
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
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) body)
    target = Z_to_bv 1 0 ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.run_hart_active step_no) (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body), info))
    (body, mem) tb ->
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys_final ->
  exists final trace,
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va) /\
    R_hart htrap final /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_wfi_boundary htrap final /\
    R_sail_reservation (hart_reservation htrap) final.
Proof.
  intros ram handle mem cs priv code ctx htrap sys_final delegated vec target Hkind Hbody Hwait Hdevices
    Hsoftware Hcache Hcontrols Hreservation HS Hepc Hsd Hmachine Hvec Hclock Hirq Hirq_active Hactive Hschedule.
  destruct (scalar_address_exception_postlude_agrees board mem h_body body exc exception va
    Hkind Hbody Hwait HS Hepc Hsd Hmachine Hvec Hclock)
    as (handler & th & Hhandler & Hhandler_state & Hhandler_active & Htrigger & Hrelated).
  destruct (ScalarAccessBoardAmoMisaligned.scalar_amo_fault_dispatch board mem body handler ctx info th Hhandler)
    as [thandler Hhandler_dispatch].
  destruct (sail_macro_active_trap_from_handler handle step_no false s mem s_irq mem body mem
    handler mem (ST.register_lookup sail_priv_reg body) ctx (sail_pc body) info ti tb thandler
    (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hirq) Hirq_active
    (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hactive)
    (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hhandler_dispatch)
    Hhandler_active Htrigger) as [trace Hrun].
  set (final := tick_clock_state (interrupt_try_step_state handler)) in *.
  assert (Hmacro : sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace).
  { unfold sail_macro_step in *. now apply ScalarAccessRetiredMacro.scalar_run_register_handler. }
  assert (Hobserved : sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va)).
  { refine (sail_scalar_macro_observes_active board step_no false (fun _ => true)
      s mem s_irq mem body mem final mem _ false ti tb trace _ Hirq Hirq_active Hactive Hmacro _).
    exact (f_equal (@Some HartOutcome) (scalar_address_exception_outcome exc exception va Hkind)). }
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
  exists final, trace. split; [exact Hmacro|]. split; [exact Hobserved|].
  split; [exact Hrelated|]. split; [exact Hround|]. split.
  - now apply R_wfi_boundary_active.
  - unfold R_sail_reservation in *. change (hart_reservation htrap = hart_reservation h_body) in Hres.
    rewrite Hres. unfold final. rewrite Hhandler_state, scalar_trap_macro_lookup_other by reflexivity.
    destruct delegated;
      first [rewrite supervisor_sync_store_state_frame by discriminate |
             rewrite sync_write_state_frame by discriminate]; exact Hreservation.
Qed.
