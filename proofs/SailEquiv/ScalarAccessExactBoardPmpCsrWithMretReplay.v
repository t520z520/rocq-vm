(** * Exact PMP and MMIO replay extended with actual Machine return *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import BitOps.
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
  ScalarAccessExactBoardPmpCsrWithWaitInterruptReplay ScalarAccessExactBoardPmpCsrWithWfiEntryReplay
  PrivEquiv_MretSret ScalarAccessBoardExactPmaObservedXret
  ScalarAccessExactBoardMretCertificate ScalarAccessExactBoardMretObservedPhase.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_mret_round_phases i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  exists cs s_irq fetched fetched_mem reentrant ti td tr tf,
    let sampled := sample_retirement_state s_irq in
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true /\
    ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None /\
    ST.register_lookup sail_priv_reg s = ST.Machine /\
    bv_extract 11 2 (ST.register_lookup mstatus_reg s) <> Z_to_bv 2 2 /\
    bv_bit (ST.register_lookup mstatus_reg s) 39 = false /\
    bv_bit (ST.register_lookup SailPostlude.sail_misa_reg s) 20 = true /\
    epc_aligned (ST.register_lookup SailPostlude.sail_misa_reg s) (ST.register_lookup mepc_reg s) /\
    ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") /\
    scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs PrivM s (sail_main_ram mem) /\
    sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti /\
    sail_run handle (Sail.dispatchInterrupt ST.Machine) (sampled, mem) None (sampled, mem) td /\
    sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
      (sampled, mem) reentrant (sampled, mem) tr /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base (Z_to_bv 32 0x30200073))
      (fetched, fetched_mem) tf.

Theorem scalar_exact_board_mret_phases_supply_certificate i s mem :
  scalar_exact_board_mret_round_phases i s mem ->
  scalar_exact_board_observed_xret_input i s mem /\ scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  destruct mem as [rom ram].
  intros (Hexit & Htick & cs & s_irq & fetched & fetched_mem & reentrant & ti & td & tr & tf &
    HS & Hactive & Htrigger & Hpriv & Hmpp & Hmpv & Hu & Halign & Help & Hdomain &
    Hupdate & Hdispatch & Hreenter & Hfetch).
  destruct (sail_scalar_certify_exact_board_mret_round_from_phases
    0x80000000 cs rom ram i s s_irq fetched fetched_mem reentrant ti td tr tf Htick HS Hactive
    Htrigger Hpriv Hmpp Hmpv Hu Halign Help Hdomain Hupdate Hdispatch Hreenter Hfetch)
    as ((body & tb & Hbody & _) & Hsafe).
  split; [|exact Hsafe].
  eapply scalar_exact_board_mret_input_from_actual_phases; eassumption.
Qed.

Section MixedMretReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_pmp_csr_or_mret_phases i s mem : Prop :=
  scalar_exact_board_pmp_csr_or_wfi_entry_phases initial_ram disk sectors i s mem \/
  scalar_exact_board_mret_round_phases i s mem.

Local Definition labelled_input i s mem : Prop :=
  (scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors i s mem \/
   scalar_exact_board_observed_wfi_entry_input i s mem) \/
  scalar_exact_board_observed_xret_input i s mem.

Local Lemma scalar_exact_board_mret_mmio_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors scalar_exact_board_observed_xret_input.
Proof.
  apply scalar_exact_board_mmio_trace_matcher_from_data.
  intros i sys h s waiting final final_mem trace [Hinvariant Hpmm] Hadmit Hrun.
  destruct (scalar_exact_board_observed_xret_ram_outcome_matcher initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun)
    as (sys1 & h1 & observation & Hmemory & Hround).
  exists sys1, h1, observation, None. split; [exact Hmemory|].
  split; [|now constructor].
  destruct Hround as [_ _ _ Hnext Hcontrols].
  exact (conj Hnext (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)).
Qed.

Local Lemma scalar_exact_board_pmp_csr_or_mret_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors labelled_input.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary [Hprevious | Hmret] Hrun.
  - exact (ScalarAccessExactBoardPmpCsrWithWfiEntryReplay.scalar_exact_board_pmp_csr_or_wfi_entry_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hprevious Hrun).
  - exact (scalar_exact_board_mret_mmio_matcher
      i sys h s waiting final final_mem trace Hboundary Hmret Hrun).
Qed.

Theorem scalar_exact_board_replay_pmp_csr_with_mret_from_phases
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_pmp_csr_or_mret_phases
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
    labelled_input inputs boundaries sf memf scalar_exact_board_pmp_csr_or_mret_matcher).
  assert (Htransport : forall start memory xs bs sf' memf',
      sail_macro_schedule handle scalar_exact_board_pmp_csr_or_mret_phases start memory xs bs sf' memf' ->
      sail_macro_schedule handle (fun i s mem => scalar_pmp_slot16_not_tor_locked s -> labelled_input i s mem /\ scalar_pmp_slot16_round_safe 0x80000000 i s mem) start memory xs bs sf' memf').
  {
    intros start memory xs bs sf' memf' Hschedule'.
    induction Hschedule' as
      [s mem | s mem i waiting si mi trace schedule rounds last memlast Hphases Hrun Hrest IH].
    - constructor.
    - econstructor; [|exact Hrun|exact IH]. intro Hslot.
      destruct Hphases as [[Hcovered | Hentry] | Hmret].
      * destruct (ScalarAccessExactBoardPmpCsrWithWfiEntryReplay.scalar_exact_board_pmp_csr_or_wait_or_interrupt_certificate
          initial_ram disk sectors i s mem Hcovered Hslot) as (Hlabel & Hsafe).
        exact (conj (or_introl (or_introl Hlabel)) Hsafe).
      * destruct (scalar_exact_board_wfi_entry_phases_supply_certificate i s mem Hentry)
          as (Hlabel & Hsafe).
        exact (conj (or_introl (or_intror Hlabel)) Hsafe).
      * destruct (scalar_exact_board_mret_phases_supply_certificate i s mem Hmret)
          as (Hlabel & Hsafe).
        exact (conj (or_intror Hlabel) Hsafe).
  }
  exact (Htransport _ _ _ _ _ _ Hschedule).
Qed.
End MixedMretReplay.
