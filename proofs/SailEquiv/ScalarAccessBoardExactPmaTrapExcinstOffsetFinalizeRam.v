(** * Exact-PMA offset trap finalization after a RAM-changing instruction *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  PCBridge ClockBridge HartStateEquiv MemComposition
  EcallEbreakEquiv EcallEbreakEquiv_TrapDispatch IrqEquivTrapBoundary IrqEquivTimerProfile
  SailBoardInputs LrScEquiv ScalarAccessUpdateMip
  ScalarAccessBoardBoundary ScalarAccessBoardControls ScalarAccessBoardCachePostlude
  ScalarAccessBoardBoundaryComposition ScalarAccessDirectTranslationCache
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardReservationProfile ScalarAccessBoardSoftwareMip
  ScalarAccessSourceBoardMacro ScalarAccessBoardPostlude WfiBoundary
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessOrdinaryTrapHandler ScalarAccessOrdinaryTrapState
  ScalarAccessOrdinaryTrapBoardFrame ScalarAccessSupervisorTrap
  ScalarAccessBoardAmoMisaligned ScalarAccessRetiredMacro ScalarAccessTrappedMacro
  ScalarAccessMacroObservation ScalarAccessBoardTrapExcinstOffset FenceEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude ScalarAccessBoardExactPmaAlignedLoadPmpTrap.

Import ListNotations.
Open Scope Z_scope.

(** Trap entry uses the faulting address [va] for tval and the reported
    offset for [access_va]. The active run supplies the updated RAM, which
    the trap handler and source postlude carry through to the next boundary. *)
Theorem scalar_exact_board_ordinary_trap_finalize_with_excinst_offset_after_ram_with_controls `{FloatOps}
    ram_size sys h h_body s s_irq body ram_body step_no exc exception va access_va reported info ti tb :
  let board := sail_rva20s64_board_config ram_size in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let mem_body := mkSailPhysicalMemory (sys_rom sys) ram_body in
  let cs := hart_csr h_body in
  let priv := hart_priv h_body in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception va in
  let htrap := apply_trap h_body false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram_body) in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target := if delegated then ST.Supervisor else ST.Machine in
  R_scalar_exact_board_boundary ram_size sys h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0 ->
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
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.Trap (ST.register_lookup sail_priv_reg body, reported, sail_pc body) =
    Sail.with_excinst_offset
      (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body)) access_va ->
  sail_run handle (Sail.run_hart_active step_no) (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Trap (ST.register_lookup sail_priv_reg body, reported, sail_pc body), info))
    (body, mem_body) tb ->
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys_final ->
  exists final trace,
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem_body trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary ram_size sys_final htrap final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board ram handle mem mem_body cs priv code ctx htrap sys_final delegated vec target Hboundary Hbody_mhartid
    Hkind Hbody Hwait Hdevices Hsoftware Hcache Hcontrols Hreservation HS Hepc Hsd Hmachine Hvec
    Hirq Hirq_active Hoffset Hactive Hschedule.
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hstart_controls.
  pose proof (scalar_exact_boundary_clock _ _ _ _ Hboundary) as Hzero.
  pose proof (scalar_exact_boundary_misa _ _ _ _ Hboundary) as Hmisa.
  pose proof (scalar_board_clock_filters_preserved s body Hcontrols Hzero) as Hzero_body.
  pose proof (proj1 (scalar_board_clock_filter_bits_clear body target Hzero_body)) as Hclock.
  destruct (scalar_address_exception_postlude_agrees board mem_body h_body body exc exception va
    Hkind Hbody Hwait HS Hepc Hsd Hmachine Hvec Hclock)
    as (handler & th & Hhandler & Hhandler_state & Hhandler_active & Htrigger & Hrelated).
  destruct (ScalarAccessBoardAmoMisaligned.scalar_amo_fault_dispatch board mem_body body handler ctx info th Hhandler)
    as [thandler Hcanonical_dispatch].
  rewrite transform_exception_context_no_h, MemComposition.bind_return in Hcanonical_dispatch.
  pose proof (sail_board_with_excinst_offset_trap_dispatch
    (ST.register_lookup sail_priv_reg body) (sail_pc body) ctx reported access_va info
    (eq_sym Hoffset)) as Hdispatch_eq.
  rewrite <- Hdispatch_eq in Hcanonical_dispatch.
  destruct (sail_macro_active_trap_from_handler handle step_no false s mem s_irq mem body mem_body
    handler mem_body (ST.register_lookup sail_priv_reg body) reported (sail_pc body) info ti tb thandler
    (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hirq) Hirq_active
    (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hactive)
    (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hcanonical_dispatch)
    Hhandler_active Htrigger) as [trace Hrun].
  set (final := tick_clock_state (interrupt_try_step_state handler)).
  change (R_hart htrap final) in Hrelated.
  assert (Hmacro : sail_macro_step handle step_no false (fun _ => true) s mem false final mem_body trace).
  { unfold sail_macro_step in *. now apply ScalarAccessRetiredMacro.scalar_run_register_handler. }
  assert (Hobserved : sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va)).
  { refine (sail_scalar_macro_observes_active board step_no false (fun _ => true)
      s mem s_irq mem body mem_body final mem_body _ false ti tb trace _ Hirq Hirq_active Hactive Hmacro _).
    assert (Houtcome : sail_exception_outcome reported = sail_exception_outcome ctx).
    { destruct (sail_with_excinst_offset_trap_context _ _ _ _ _ (eq_sym Hoffset))
        as [offset ->].
      unfold sail_exception_outcome, scalar_exception_context_set_offset. reflexivity. }
    exact (f_equal (@Some HartOutcome)
      (eq_trans Houtcome (scalar_address_exception_outcome exc exception va Hkind))). }
  destruct (ScalarAccessBoardExactPmaAlignedLoadPmpTrap.scalar_ordinary_trap_source_frame
    h_body code va) as (Htlb & Hres & Hsw & Hstce & Hactive_source).
  destruct (scalar_address_trap_board_frame sys htrap ram_body body priv code va (hart_pc htrap)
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
    exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s htrap final ram_body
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

Theorem scalar_exact_board_ordinary_trap_finalize_with_excinst_offset_after_ram `{FloatOps}
    ram_size sys h h_body s s_irq body ram_body step_no exc exception va access_va reported info ti tb :
  let board := sail_rva20s64_board_config ram_size in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let mem_body := mkSailPhysicalMemory (sys_rom sys) ram_body in
  let cs := hart_csr h_body in
  let priv := hart_priv h_body in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception va in
  let htrap := apply_trap h_body false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram_body) in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target := if delegated then ST.Supervisor else ST.Machine in
  R_scalar_exact_board_boundary ram_size sys h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0 ->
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
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.Trap (ST.register_lookup sail_priv_reg body, reported, sail_pc body) =
    Sail.with_excinst_offset
      (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body)) access_va ->
  sail_run handle (Sail.run_hart_active step_no) (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Trap (ST.register_lookup sail_priv_reg body, reported, sail_pc body), info))
    (body, mem_body) tb ->
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys_final ->
  exists final trace,
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem_body trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary ram_size sys_final htrap final.
Proof.
  intros board ram handle mem mem_body cs priv code ctx htrap sys_final delegated vec target Hboundary Hbody_mhartid
    Hkind Hbody Hwait Hdevices Hsoftware Hcache Hcontrols Hreservation HS Hepc Hsd Hmachine Hvec
    Hirq Hirq_active Hoffset Hactive Hschedule.
  destruct (scalar_exact_board_ordinary_trap_finalize_with_excinst_offset_after_ram_with_controls
    ram_size sys h h_body s s_irq body ram_body step_no exc exception va access_va reported info ti tb
    Hboundary Hbody_mhartid Hkind Hbody Hwait Hdevices Hsoftware Hcache Hcontrols Hreservation HS
    Hepc Hsd Hmachine Hvec Hirq Hirq_active Hoffset Hactive Hschedule)
    as (final & trace & Hmacro & Hobserve & Hclocked & Hrelated & _).
  exists final, trace. exact (conj Hmacro (conj Hobserve (conj Hclocked Hrelated))).
Qed.
