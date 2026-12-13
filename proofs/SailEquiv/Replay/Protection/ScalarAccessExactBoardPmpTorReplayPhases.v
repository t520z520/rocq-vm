(** * Labelled replay admission for the TOR setup and its return to User *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge MacroSchedule
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaCertifiedMatcherReplay
  ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaLabelledMmioTraceReplay ScalarAccessBoardExactPmaLabelledMemoryCsrReplay
  ScalarAccessBoardExactPmaBeforeInstructionReplay ScalarAccessBoardExactPmaObservedXret
  ScalarAccessBoardExactPmaObservedEpcWrite ScalarAccessBoardExactPmaUpperSchedule
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardPmpCsrCertifiedReplay ScalarAccessExactBoardPmpCsrObservedPhases
  ScalarAccessExactBoardPmpCsrWithMretReplay ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase
  ScalarAccessExactBoardPmpTorPreludePhases ScalarAccessExactBoardPmpTorPreludeCertificate.

Open Scope Z_scope.

Section TorReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_tor_replay_input i s mem : Prop :=
  ScalarAccessExactBoardPmpCsrWithMretReplay.labelled_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_upper_input i s mem.

Theorem scalar_exact_board_tor_replay_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors scalar_exact_board_tor_replay_input.
Proof.
  unfold scalar_exact_board_tor_replay_input.
  apply scalar_exact_board_mmio_trace_matcher_union.
  - apply ScalarAccessExactBoardPmpCsrWithMretReplay.scalar_exact_board_pmp_csr_or_mret_matcher.
  - apply scalar_exact_board_mmio_trace_matcher_from_data.
    intros i sys h s waiting final final_mem trace [Hinvariant Hpmm] Hadmit Hrun.
    destruct (scalar_exact_board_observed_upper_outcome_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun)
      as (sys1 & h1 & observation & Hmemory & Hround).
    exists sys1, h1, observation, None. split; [exact Hmemory|].
    split; [|now constructor].
    destruct Hround as [_ _ _ Hnext Hcontrols].
    exact (conj Hnext (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)).
Qed.

Local Ltac select_labelled_input expected :=
  lazymatch goal with
  | |- ?branch \/ _ =>
    first [lazymatch branch with context[expected] => left end
          | right; select_labelled_input expected]
  end.

Theorem scalar_exact_board_tor_prelude_replay_certificate k i s mem :
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  scalar_pmp_slot16_not_tor_locked s ->
  scalar_exact_board_csr_round_phases 0x80000000 i s mem (scalar_tor_prelude_csr k)
    (scalar_tor_prelude_operand k) (Z_to_bv 5 0) (scalar_tor_prelude_immediate k) ST.CSRRW ->
  scalar_exact_board_tor_replay_input i s mem /\ scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  intros Hexit Htick Hslot Hphase.
  split.
  - left. left. left.
    destruct (scalar_exact_board_tor_prelude_phase_admission k i s mem Hexit Htick Hphase)
      as [Hpmp|Hepc].
    + exact (scalar_exact_board_pmp_csr_phases_supply_labelled_input
        initial_ram disk sectors i s mem Hexit Htick Hpmp Hslot).
    + unfold scalar_exact_board_labelled_memory_csr_mmio_input.
      select_labelled_input scalar_exact_board_labelled_memory_csr_input.
      unfold scalar_exact_board_labelled_memory_csr_input.
      left. left. split; [exact Hexit|]. split.
      { unfold macro_ticks_once. now rewrite Htick. }
      intros sys h waiting final final_mem trace execution info _ _ _ _.
      unfold scalar_exact_board_labelled_memory_csr_active_input.
      select_labelled_input scalar_exact_board_observed_epc_write_input. exact Hepc.
  - exact (scalar_exact_board_tor_prelude_round_safe k i s mem Hexit Htick Hslot Hphase).
Qed.

End TorReplay.
