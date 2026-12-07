(** * A concrete WFI idle round at the exact PMA board boundary *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs SailIrqUpdate ClockBridge PCBridge FenceEquiv
  SeqMacroOutcome BoundaryOutcomeAgreement LrScEquiv WfiBoundary ClintEquiv_Profile SigEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull IrqEquivSourceMipBridge PrivEquiv_MretSretMacro
  ScalarAccessBoardWfiIdle ScalarAccessWfiWakeDecision ScalarAccessUpdateMip
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardCachePostlude
  ScalarAccessBoardSoftwareMip ScalarAccessDirectTranslationCache ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_wfi_idle_macro `{FloatOps} ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let h' := tick_waiting_hart h in
  let final := tick_clock_state sampled in
  let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0 ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct
      (board_to_platform_cfg board 0) irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HWfiIdle []) h' (sys_ram sys) /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem true final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem true trace HWfiIdle /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    R_scalar_exact_board_boundary ram_size sys' h' final.
Proof.
  intros board irqs mtime mem bus s_irq sampled h' final sys' Hboundary Hwait Hquiet.
  pose proof (scalar_exact_board_boundary_misa sys h s ram_size Hboundary) as Hmisa_value.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware
    Hsaved Hreserve Hzero Hmisa Hid].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa_value; reflexivity).
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (t_update & Hirq & Hirq_rel & Hinputs & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (sail_wfi_sampled_should_wake_matches_pending reject_effects h s_irq irqs mtime
    Hirq_rel HS_irq Hinputs Hmask) as (tw & Hwake).
  assert (Hnowake : exists tw, sail_run (with_registers reject_effects) (Sail.shouldWakeForInterrupt tt)
    sampled false sampled tw).
  { exists tw. rewrite Hquiet in Hwake. exact Hwake. }
  destruct (Hsaved Hwait) as (info & Hinitial & _ & _).
  assert (Hirq_state : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq =
    ST.HART_WAITING (ST.WAIT_WFI, info)).
  { unfold s_irq. rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity.
    exact Hinitial. }
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  pose proof (proj1 (scalar_board_clock_bits_after_sampling s
    (ST.register_lookup sail_priv_reg sampled) Hzero)) as Hfilter.
  destruct (scalar_sail_wfi_idle_macro_from_runs board step_no irqs mtime bus h (sys_ram sys)
    s mem s_irq info t_update Hbuffer Hwait Hquiet eq_refl Hirq Hinitial Hirq_state
    Hnowake Hsample Hfilter) as (trace & Hsource & Hrun & Houtcome & Hrelated).
  assert (Hschedule : clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys').
  { eapply scalar_sail_board_source_macro_realizes_sys_steps with
      (observation := mkHartMacroObservation HWfiIdle []); try eassumption.
    - exact (scalar_sail_board_ram_trace_routes ram_size).
    - constructor. }
  assert (Hlookup : forall r,
    ST.register_beq r sail_mtime_reg = false ->
    ST.register_beq r sail_mcycle_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r final = ST.register_lookup r s).
  { intros r Htime Hcycle Hinc Hmip. unfold final, sampled, s_irq.
    now rewrite tick_clock_lookup_other, sample_retirement_lookup_other,
      ScalarAccessUpdateMip.scalar_mip_update_lookup by assumption. }
  assert (Hdevices_final : R_sail_board_devices sys' final).
  { destruct Hdev as [[Hmsip Hcmp Htime] Hsignals]. constructor.
    - apply clint_clock_tick_preserves_R_hart_zero. constructor; unfold sampled, s_irq;
        rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
          by reflexivity; assumption.
    - unfold R_sail_sig in *. now rewrite !Hlookup by reflexivity. }
  assert (Hsoftware_final : scalar_mip_software_frame (hart_csr h') final).
  { eapply scalar_software_mip_frame_congr with (cs := hart_csr h) (s := s_irq);
      [reflexivity|reflexivity| |].
    - unfold sail_mip_raw, final, sampled.
      now rewrite tick_clock_lookup_other, sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  exists trace. split; [exact Hsource|]. split; [exact Hrun|].
  split; [exact Houtcome|]. split; [exact Hschedule|].
  constructor; try assumption.
  - intros hid Hhid.
    change (<[0%nat := h']> (sys_harts sys) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle.
  - change (<[0%nat := h']> (sys_harts sys) !! 0%nat = Some h'). apply lookup_insert_eq.
  - change (R_scalar_direct_translation_cache (hart_tlb h) final).
    apply scalar_direct_cache_lookup_frame with (s := s); [apply Hlookup; reflexivity|exact Hcache].
  - eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. unfold scalar_exact_board_sv39_control_registers in Hin.
    simpl in Hin. destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; apply Hlookup; reflexivity.
  - intros Hwaiting. destruct (Hsaved Hwaiting) as (saved & Hstate & Hinsn & Hpc).
    exists saved. split.
    + unfold sail_hart_state. rewrite Hlookup by reflexivity. exact Hstate.
    + split; [exact Hinsn|]. unfold sail_nextpc. rewrite Hlookup by reflexivity. exact Hpc.
  - change (R_sail_reservation (hart_reservation h) final).
    unfold R_sail_reservation in *. now rewrite Hlookup by reflexivity.
  - unfold scalar_board_clock_filters_clear. now rewrite !Hlookup by reflexivity.
  - exact (scalar_board_silent_schedule_preserves_misa board sys sys' Hschedule Hmisa).
  - now rewrite Hlookup by reflexivity.
Qed.
