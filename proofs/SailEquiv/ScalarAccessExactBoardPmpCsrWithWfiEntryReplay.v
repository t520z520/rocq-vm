(** * Exact PMP and MMIO replay extended with actual WFI entry *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness DirectRelaxedBoard ClockBridge
  IrqEquivTimerProfile MachineRegisterEquiv WfiEquiv_ActiveBody
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaDataOutcomeSchedule ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaLabelledMmioTraceReplay ScalarAccessBoardExactPmaCertifiedMatcherReplay
  ScalarAccessBoardExactPmaObservedWfiEntry ScalarAccessBoardExactPmaLabelledWfiInstruction
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardBareFetchSlot16Trace ScalarAccessExactBoardWfiEntryCertificate
  ScalarAccessExactBoardWfiEntryObservedPhase ScalarAccessExactBoardWfiIdleLabelledPhase
  ScalarAccessExactBoardWfiWakeLabelledPhase ScalarAccessExactBoardPendingInterruptCertificate
  ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase ScalarAccessExactBoardPmpCsrWithUnimplementedReplay
  ScalarAccessExactBoardPmpCsrWithWaitInterruptReplay.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_wfi_entry_round_phases i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  exists cs s_irq fetched fetched_mem pm reentrant ti t_dispatch t_reenter t_fetch,
    let sampled := sample_retirement_state s_irq in
    (pm = PrivM \/ pm = PrivS) /\
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true /\
    ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
    ST.register_lookup sail_priv_reg s = sail_privilege_of pm /\
    sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti /\
    sail_run handle (Sail.dispatchInterrupt (sail_privilege_of pm))
      (sampled, mem) None (sampled, mem) t_dispatch /\
    sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (sail_privilege_of pm))
      (sampled, mem) reentrant (sampled, mem) t_reenter /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base wfi_base_word) (fetched, fetched_mem) t_fetch /\
    scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs pm s (sail_main_ram mem) /\
    ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0").

Theorem scalar_exact_board_wfi_entry_phases_supply_certificate i s mem :
  scalar_exact_board_wfi_entry_round_phases i s mem ->
  scalar_exact_board_observed_wfi_entry_input i s mem /\ scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  destruct mem as [rom ram].
  intros (Hexit & Htick & cs & s_irq & fetched & fetched_mem & pm & reentrant &
    ti & t_dispatch & t_reenter & t_fetch & Hpm & HS & Hactive & Hpriv & Hupdate &
    Hdispatch & Hreenter & Hfetch & Hdomain & Help).
  destruct (sail_scalar_certify_exact_board_wfi_entry_round_from_phases
    0x80000000 cs rom ram i s s_irq fetched fetched_mem pm reentrant ti t_dispatch t_reenter t_fetch
    Htick Hpm HS Hactive Hpriv Hupdate Hdispatch Hreenter Hfetch Hdomain Help)
    as ((tb & Hbody) & Hsafe).
  split; [|exact Hsafe].
  eapply scalar_exact_board_wfi_entry_input_from_actual_phases; eassumption.
Qed.

Section MixedWfiEntryReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_pmp_csr_or_wfi_entry_phases i s mem : Prop :=
  scalar_exact_board_pmp_csr_or_wait_or_interrupt_phases initial_ram disk sectors i s mem \/
  scalar_exact_board_wfi_entry_round_phases i s mem.

Local Definition labelled_input i s mem : Prop :=
  scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_wfi_entry_input i s mem.

Local Lemma scalar_exact_board_wfi_entry_mmio_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors scalar_exact_board_observed_wfi_entry_input.
Proof.
  apply scalar_exact_board_mmio_trace_matcher_from_data.
  intros i sys h s waiting final final_mem trace [Hinvariant Hpmm] Hadmit Hrun.
  destruct (scalar_exact_board_labelled_wfi_entry_matcher initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun)
    as (sys1 & h1 & observation & Hmemory & Hround).
  exists sys1, h1, observation, None. split; [exact Hmemory|].
  split; [|now constructor].
  destruct Hround as [_ _ _ Hnext Hcontrols].
  exact (conj Hnext (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)).
Qed.

Local Lemma scalar_exact_board_pmp_csr_or_wfi_entry_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors labelled_input.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary [Hprevious | Hentry] Hrun.
  - exact (scalar_exact_board_labelled_memory_csr_mmio_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hprevious Hrun).
  - exact (scalar_exact_board_wfi_entry_mmio_matcher
      i sys h s waiting final final_mem trace Hboundary Hentry Hrun).
Qed.

Local Lemma scalar_exact_board_pmp_csr_or_wait_or_interrupt_certificate i s mem :
  scalar_exact_board_pmp_csr_or_wait_or_interrupt_phases initial_ram disk sectors i s mem ->
  scalar_pmp_slot16_not_tor_locked s ->
  scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors i s mem /\
  scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  intros [[Hcovered | Hidle] | [Hwake | Hinterrupt]] Hslot.
  - destruct Hcovered as [[Hordinary | Hextra] | (Hexit & Htick & [Hdenied | Hunimplemented])].
    + exact (ScalarAccessExactBoardPmpCsrWithUnimplementedReplay.scalar_exact_board_pmp_csr_or_unimplemented_phases_supply_certificate
        initial_ram disk sectors i s mem Hordinary Hslot).
    + exact (Hextra Hslot).
    + exact (scalar_exact_board_privilege_denied_pmp_phases_supply_certificate initial_ram disk sectors
        i s mem Hexit Htick Hdenied).
    + exact (scalar_exact_board_unimplemented_pmp_bare_phases_supply_certificate initial_ram disk sectors
        i s mem Hexit Htick Hunimplemented).
  - exact (scalar_exact_board_wfi_idle_phases_supply_certificate initial_ram disk sectors i s mem Hidle).
  - exact (scalar_exact_board_wfi_wake_phases_supply_certificate initial_ram disk sectors i s mem Hwake).
  - exact (scalar_exact_board_ordinary_interrupt_phases_supply_certificate initial_ram disk sectors i s mem Hinterrupt).
Qed.

Theorem scalar_exact_board_replay_pmp_csr_with_wfi_entry_from_phases
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_pmp_csr_or_wfi_entry_phases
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
  apply (scalar_exact_board_replay_mmio_from_reset_with_certified_matcher initial_ram disk sectors
    labelled_input inputs boundaries sf memf scalar_exact_board_pmp_csr_or_wfi_entry_matcher).
  assert (Htransport : forall start memory xs bs sf' memf',
      sail_macro_schedule handle scalar_exact_board_pmp_csr_or_wfi_entry_phases start memory xs bs sf' memf' ->
      sail_macro_schedule handle (fun i s mem => scalar_pmp_slot16_not_tor_locked s -> labelled_input i s mem /\ scalar_pmp_slot16_round_safe 0x80000000 i s mem) start memory xs bs sf' memf').
  {
    intros start memory xs bs sf' memf' Hschedule'.
    induction Hschedule' as
      [s mem | s mem i waiting si mi trace schedule rounds last memlast Hphases Hrun Hrest IH].
    - constructor.
    - econstructor; [|exact Hrun|exact IH]. intro Hslot.
      destruct Hphases as [Hcovered | Hentry].
      + destruct (scalar_exact_board_pmp_csr_or_wait_or_interrupt_certificate i s mem Hcovered Hslot)
          as (Hlabel & Hsafe). exact (conj (or_introl Hlabel) Hsafe).
      + destruct (scalar_exact_board_wfi_entry_phases_supply_certificate i s mem Hentry)
          as (Hlabel & Hsafe). exact (conj (or_intror Hlabel) Hsafe).
  }
  exact (Htransport _ _ _ _ _ _ Hschedule).
Qed.
End MixedWfiEntryReplay.
