(** * Exact labelled admission for privilege-denied PMP CSR rounds *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness DirectRelaxedBoard ClockBridge
  IrqEquivTimerProfile TrapEquivEntry TrapEquivSupervisor MachineRegisterEquiv ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaLabelledMemoryCsrReplay ScalarAccessBoardExactPmaLabelledMmioTraceReplay
  ScalarAccessBoardExactPmaCertifiedMmioReplay ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessPrivPmpDenied ScalarAccessExactBoardBareFetchSlot16Trace ScalarAccessUpdateMipRegisterFrame
  ScalarAccessExactBoardPmpCsrCertifiedReplay ScalarAccessExactBoardPmpCsrObservedPhases
  ScalarAccessExactBoardPrivilegeDeniedPmpRoundCertificate ScalarAccessExactBoardPrivilegeDeniedPmpObservedPhase
  ScalarAccessBoardExactPmaObservedPrivPmpFault ScalarAccessExactBoardPmpCsrWithUnimplementedReplay
  ScalarAccessBoardExactPmaObservedUnimplementedPmpFault ScalarAccessExactBoardUnimplementedPmpObservedPhase
  ScalarAccessUnimplementedPmpDenied.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_privilege_denied_pmp_bare_round_phases (i : macro_input) s mem : Prop :=
  exists cs s_irq fetched fetched_mem pm target operand rd immediate op reentrant
    ti t_dispatch t_reenter t_fetch dest,
    let sampled := sample_retirement_state s_irq in
    let cause := exception_code ExcIllegalInstr in
    let med := ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s in
    let delegated := (negb (bool_decide (pm = PrivM)) && bv_bit med (Z.to_N cause))%bool in
    let vector := if delegated then ST.register_lookup sail_stvec_reg s
    else ST.register_lookup sail_mtvec_reg s in
    scalar_priv_pmp_denied target pm /\
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true /\
    ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
    sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti /\
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None /\
    ST.register_lookup sail_priv_reg s = sail_privilege_of pm /\
    sail_run handle (Sail.dispatchInterrupt (sail_privilege_of pm)) (sampled, mem) None (sampled, mem) t_dispatch /\
    sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (sail_privilege_of pm))
      (sampled, mem) reentrant (sampled, mem) t_reenter /\
    sail_run handle (Sail.fetch tt) (sampled, mem)
      (ST.F_Base (scalar_priv_pmp_word target operand rd immediate op))
      (fetched, fetched_mem) t_fetch /\
    scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs pm s (sail_main_ram mem) /\
    ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") /\
    Sail.tvec_addr vector (Z_to_bv 64 cause) =
      Some dest.

Definition scalar_exact_board_unimplemented_pmp_bare_round_phases (i : macro_input) s mem : Prop :=
  exists cs s_irq fetched fetched_mem pm target operand rd immediate op reentrant
    ti t_dispatch t_reenter t_fetch dest,
    let sampled := sample_retirement_state s_irq in
    let cause := exception_code ExcIllegalInstr in
    let med := ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s in
    let delegated := (negb (bool_decide (pm = PrivM)) && bv_bit med (Z.to_N cause))%bool in
    let vector := if delegated then ST.register_lookup sail_stvec_reg s
    else ST.register_lookup sail_mtvec_reg s in
    scalar_unimplemented_pmp_target target /\
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true /\
    ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
    sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti /\
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None /\
    ST.register_lookup sail_priv_reg s = sail_privilege_of pm /\
    sail_run handle (Sail.dispatchInterrupt (sail_privilege_of pm)) (sampled, mem) None (sampled, mem) t_dispatch /\
    sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (sail_privilege_of pm))
      (sampled, mem) reentrant (sampled, mem) t_reenter /\
    sail_run handle (Sail.fetch tt) (sampled, mem)
      (ST.F_Base (scalar_unimplemented_pmp_word target operand rd immediate op))
      (fetched, fetched_mem) t_fetch /\
    scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs pm s (sail_main_ram mem) /\
    ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") /\
    Sail.tvec_addr vector (Z_to_bv 64 cause) =
      Some dest.

Section MixedPmpCsrReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Local Ltac select_labelled_input expected :=
  lazymatch goal with
  | |- ?branch \/ _ =>
    first [lazymatch branch with context[expected] => left end
          | right; select_labelled_input expected]
  end.

Theorem scalar_exact_board_privilege_denied_pmp_phases_supply_certificate i s mem :
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  scalar_exact_board_privilege_denied_pmp_bare_round_phases i s mem ->
  scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors i s mem /\
  scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  destruct mem as [rom ram].
  intros Hexit Htick (cs & s_irq & fetched & fetched_mem & pm & target & operand & rd & immediate &
    op & reentrant & ti & t_dispatch & t_reenter & t_fetch & dest & Htarget & HS & Hinitial &
    Hupdate & Htrigger_initial & Hpriv & Hdispatch & Hreenter & Hfetch & Hdomain & Help & Hvec).
  assert (Hactive : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_hart_state_reg s_irq eq_refl).
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s
      (mkSailPhysicalMemory rom ram) s_irq ti SailPostlude.sail_hart_state_reg HS
      eq_refl eq_refl Hupdate).
    exact Hinitial. }
  assert (Htrigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_written_trigger_index_reg s_irq eq_refl).
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s
      (mkSailPhysicalMemory rom ram) s_irq ti SailPostlude.sail_written_trigger_index_reg HS
      eq_refl eq_refl Hupdate).
    exact Htrigger_initial. }
  destruct (sail_scalar_certify_exact_board_privilege_denied_pmp_bare_round_from_phases
    0x80000000 cs rom ram i s s_irq fetched fetched_mem pm target operand rd immediate op
    reentrant ti t_dispatch t_reenter t_fetch dest Htick Htarget HS Hupdate Hactive
    Htrigger Hpriv Hdispatch Hreenter Hfetch Hdomain Help Hvec) as ((tb & Hbody) & Hsafe).
  split; [|exact Hsafe].
  unfold scalar_exact_board_labelled_memory_csr_mmio_input.
  select_labelled_input scalar_exact_board_labelled_memory_csr_input.
  unfold scalar_exact_board_labelled_memory_csr_input. left. left.
  split; [exact Hexit|]. split.
  { unfold macro_ticks_once. now rewrite Htick. }
  intros sys h waiting final final_mem trace execution step_info Hmemory Hboundary Hrun Hobserved.
  unfold scalar_exact_board_labelled_memory_csr_active_input.
  select_labelled_input scalar_exact_board_observed_illegal_priv_pmp_input.
  eapply scalar_exact_board_privilege_denied_pmp_active_phase_supplies_observation; eassumption.
Qed.

Theorem scalar_exact_board_unimplemented_pmp_bare_phases_supply_certificate i s mem :
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  scalar_exact_board_unimplemented_pmp_bare_round_phases i s mem ->
  scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors i s mem /\
  scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  destruct mem as [rom ram].
  intros Hexit Htick (cs & s_irq & fetched & fetched_mem & pm & target & operand & rd & immediate &
    op & reentrant & ti & t_dispatch & t_reenter & t_fetch & dest & Htarget & HS & Hinitial &
    Hupdate & Htrigger_initial & Hpriv & Hdispatch & Hreenter & Hfetch & Hdomain & Help & Hvec).
  assert (Hactive : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_hart_state_reg s_irq eq_refl).
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s
      (mkSailPhysicalMemory rom ram) s_irq ti SailPostlude.sail_hart_state_reg HS
      eq_refl eq_refl Hupdate).
    exact Hinitial. }
  assert (Htrigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_written_trigger_index_reg s_irq eq_refl).
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s
      (mkSailPhysicalMemory rom ram) s_irq ti SailPostlude.sail_written_trigger_index_reg HS
      eq_refl eq_refl Hupdate).
    exact Htrigger_initial. }
  destruct (sail_scalar_certify_exact_board_unimplemented_pmp_bare_round_from_phases
    0x80000000 cs rom ram i s s_irq fetched fetched_mem pm target operand rd immediate op
    reentrant ti t_dispatch t_reenter t_fetch dest Htick Htarget HS Hupdate Hactive
    Htrigger Hpriv Hdispatch Hreenter Hfetch Hdomain Help Hvec) as ((tb & Hbody) & Hsafe).
  split; [|exact Hsafe].
  unfold scalar_exact_board_labelled_memory_csr_mmio_input.
  select_labelled_input scalar_exact_board_labelled_memory_csr_input.
  unfold scalar_exact_board_labelled_memory_csr_input. left. left.
  split; [exact Hexit|]. split.
  { unfold macro_ticks_once. now rewrite Htick. }
  intros sys h waiting final final_mem trace execution step_info Hmemory Hboundary Hrun Hobserved.
  unfold scalar_exact_board_labelled_memory_csr_active_input.
  select_labelled_input scalar_exact_board_observed_illegal_unimplemented_pmp_input.
  eapply scalar_exact_board_unimplemented_pmp_active_phase_supplies_observation; eassumption.
Qed.

Definition scalar_exact_board_pmp_csr_or_privilege_denied_phases i s mem : Prop :=
  scalar_exact_board_pmp_csr_or_certified_labelled_round initial_ram disk sectors i s mem \/
  (input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
    (scalar_exact_board_privilege_denied_pmp_bare_round_phases i s mem \/
     scalar_exact_board_unimplemented_pmp_bare_round_phases i s mem)).

Theorem scalar_exact_board_replay_pmp_csr_with_privilege_denied_from_phases
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_pmp_csr_or_privilege_denied_phases
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_mmio_trace_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    sail_schedule_outcomes handle s0 (board_memory sys0) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) boundaries /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros sys0 h0 s0 Hschedule.
  apply (scalar_exact_board_replay_pmp_csr_with_certified_labelled_rounds_from_reset
    initial_ram disk sectors inputs boundaries sf memf).
  assert (Htransport : forall start memory xs bs sf' memf',
      sail_macro_schedule handle scalar_exact_board_pmp_csr_or_privilege_denied_phases start memory xs bs sf' memf' ->
      sail_macro_schedule handle (scalar_exact_board_pmp_csr_or_certified_labelled_round initial_ram disk sectors) start memory xs bs sf' memf').
  {
    intros start memory xs bs sf' memf' Hschedule'.
    induction Hschedule' as
      [s mem | s mem i waiting si mi trace schedule rounds last memlast Hphases Hrun Hrest IH].
    - constructor.
    - econstructor; [|exact Hrun|exact IH].
      destruct Hphases as [Hcertified | (Hexit & Htick & Hdenied)].
      + exact Hcertified.
      + right. intros _. destruct Hdenied as [Hprivilege | Hunimplemented].
        * exact (scalar_exact_board_privilege_denied_pmp_phases_supply_certificate i s mem Hexit Htick Hprivilege).
        * exact (scalar_exact_board_unimplemented_pmp_bare_phases_supply_certificate i s mem Hexit Htick Hunimplemented).
  }
  exact (Htransport _ _ _ _ _ _ Hschedule).
Qed.

End MixedPmpCsrReplay.
