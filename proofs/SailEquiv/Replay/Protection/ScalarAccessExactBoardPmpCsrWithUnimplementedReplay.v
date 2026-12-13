(** * Exact reset replay of successful and unimplemented PMP CSR rounds *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness DirectRelaxedBoard ClockBridge
  IrqEquivTimerProfile TrapEquivEntry ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaLabelledMemoryCsrReplay ScalarAccessBoardExactPmaLabelledMmioTraceReplay
  ScalarAccessBoardExactPmaCertifiedMmioReplay ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessUnimplementedPmpDenied ScalarAccessExactBoardRamFetchRegisterFrame
  ScalarAccessExactBoardPmpCsrCertifiedReplay ScalarAccessExactBoardPmpCsrObservedPhases
  ScalarAccessExactBoardUnimplementedPmpRoundCertificate ScalarAccessExactBoardUnimplementedPmpObservedPhase
  ScalarAccessBoardExactPmaObservedUnimplementedPmpFault.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_exact_board_unimplemented_pmp_machine_round_phases (i : macro_input) s mem : Prop :=
  exists cs s_irq fetched fetched_mem target operand rd immediate op reentrant
    ti t_dispatch t_reenter t_fetch dest,
    let sampled := sample_retirement_state s_irq in
    scalar_unimplemented_pmp_target target /\
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true /\
    ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
    sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti /\
    ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt /\
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None /\
    ST.register_lookup sail_priv_reg s = ST.Machine /\
    sail_run handle (Sail.dispatchInterrupt ST.Machine) (sampled, mem) None (sampled, mem) t_dispatch /\
    sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
      (sampled, mem) reentrant (sampled, mem) t_reenter /\
    sail_run handle (Sail.fetch tt) (sampled, mem)
      (ST.F_Base (scalar_unimplemented_pmp_word target operand rd immediate op))
      (fetched, fetched_mem) t_fetch /\
    scalar_exact_board_ram_fetch_domain 0x80000000 cs s (sail_main_ram mem) /\
    ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") /\
    Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s) (Z_to_bv 64 (exception_code ExcIllegalInstr)) =
      Some dest.

Section MixedPmpCsrReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Local Ltac select_labelled_input expected :=
  lazymatch goal with
  | |- ?branch \/ _ =>
    first [lazymatch branch with context[expected] => left end
          | right; select_labelled_input expected]
  end.

Local Lemma scalar_exact_board_unimplemented_pmp_phases_supply_certificate i s mem :
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  scalar_exact_board_unimplemented_pmp_machine_round_phases i s mem ->
  scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors i s mem /\
  scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  destruct mem as [rom ram].
  intros Hexit Htick (cs & s_irq & fetched & fetched_mem & target & operand & rd & immediate &
    op & reentrant & ti & t_dispatch & t_reenter & t_fetch & dest & Htarget & HS & Hinitial &
    Hupdate & Hactive & Htrigger & Hpriv & Hdispatch & Hreenter & Hfetch & Hdomain & Help & Hvec).
  destruct (sail_scalar_certify_exact_board_unimplemented_pmp_machine_round_from_phases_with_active
    0x80000000 cs rom ram i s s_irq fetched fetched_mem target operand rd immediate op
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

Definition scalar_exact_board_pmp_csr_or_unimplemented_round_phases i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  (scalar_exact_board_pmp_csr_round_phases 0x80000000 i s mem \/
   scalar_exact_board_unimplemented_pmp_machine_round_phases i s mem).

Local Definition labelled_round_certificate i s mem :=
  scalar_pmp_slot16_not_tor_locked s ->
  scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors i s mem /\
  scalar_pmp_slot16_round_safe 0x80000000 i s mem.

Local Lemma scalar_exact_board_pmp_csr_or_unimplemented_phases_supply_certificate i s mem :
  scalar_exact_board_pmp_csr_or_unimplemented_round_phases i s mem ->
  labelled_round_certificate i s mem.
Proof.
  intros (Hexit & Htick & [Hretired | Hdenied]) Hslot.
  - split.
    + exact (scalar_exact_board_pmp_csr_phases_supply_labelled_input initial_ram disk sectors
        i s mem Hexit Htick Hretired Hslot).
    + exact (scalar_exact_board_pmp_csr_phases_supply_round_certificate 0x80000000 i s mem Hretired Hslot).
  - exact (scalar_exact_board_unimplemented_pmp_phases_supply_certificate
      i s mem Hexit Htick Hdenied).
Qed.

Local Lemma scalar_exact_board_schedule_with_phase_certificates admissible
    s mem inputs boundaries sf memf :
  (forall i st m, admissible i st m -> labelled_round_certificate i st m) ->
  sail_macro_schedule handle admissible s mem inputs boundaries sf memf ->
  sail_macro_schedule handle labelled_round_certificate s mem inputs boundaries sf memf.
Proof.
  intros Hcertify Hschedule.
  induction Hschedule as
    [s mem | s mem i waiting si mi trace schedule rounds last memlast Hphases Hrun Hrest IH].
  - constructor.
  - econstructor; [exact (Hcertify i s mem Hphases)|exact Hrun|exact IH].
Qed.

Definition scalar_exact_board_pmp_csr_or_certified_labelled_round i s mem : Prop :=
  scalar_exact_board_pmp_csr_or_unimplemented_round_phases i s mem \/
  (scalar_pmp_slot16_not_tor_locked s ->
    scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors i s mem /\
    scalar_pmp_slot16_round_safe 0x80000000 i s mem).

Theorem scalar_exact_board_replay_pmp_csr_or_unimplemented_from_phases
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_pmp_csr_or_unimplemented_round_phases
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
  apply (scalar_exact_board_replay_labelled_memory_csr_mmio_from_reset_with_round_certificates
    initial_ram disk sectors inputs boundaries sf memf).
  eapply scalar_exact_board_schedule_with_phase_certificates; [|exact Hschedule].
  exact scalar_exact_board_pmp_csr_or_unimplemented_phases_supply_certificate.
Qed.

Theorem scalar_exact_board_replay_pmp_csr_with_certified_labelled_rounds_from_reset
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_pmp_csr_or_certified_labelled_round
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
  apply (scalar_exact_board_replay_labelled_memory_csr_mmio_from_reset_with_round_certificates
    initial_ram disk sectors inputs boundaries sf memf).
  eapply scalar_exact_board_schedule_with_phase_certificates; [|exact Hschedule].
  intros i s mem [Hphases | Hcertificate].
  - now apply scalar_exact_board_pmp_csr_or_unimplemented_phases_supply_certificate.
  - exact Hcertificate.
Qed.

End MixedPmpCsrReplay.
