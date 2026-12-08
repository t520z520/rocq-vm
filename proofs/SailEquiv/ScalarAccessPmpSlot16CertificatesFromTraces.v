(** * Derive per-round certificates from the traces of an actual schedule *)
From Stdlib Require Import List.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge MacroSchedule SailScalarPhysicalBus
  ScalarAccessBoardInitialBare ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessPmpSlot16CertifiedSchedule.

Theorem scalar_exact_board_schedule_certificates_from_slot16_traces
    ram_size admissible s mem inputs rounds sf mf :
  let effects := sail_scalar_physical_effects (sail_rva20s64_board_config ram_size) in
  sail_macro_schedule effects admissible s mem inputs rounds sf mf ->
  Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds ->
  sail_macro_schedule effects
    (fun i r m => scalar_pmp_slot16_not_tor_locked r ->
      admissible i r m /\ scalar_pmp_slot16_round_safe ram_size i r m)
    s mem inputs rounds sf mf.
Proof.
  cbv zeta.
  induction 1 as [s mem | s mem i waiting si mi trace inputs rounds sf mf Hadmit Hrun Hrest IH].
  - intros _. constructor.
  - intros Hsafe. inversion Hsafe as [|round tail Htrace Htail]; subst.
    econstructor.
    + intros _. split; [exact Hadmit|].
      exact (scalar_pmp_slot16_round_safe_from_run ram_size i s mem waiting si mi trace Hrun Htrace).
    + exact Hrun.
    + exact (IH Htail).
Qed.
