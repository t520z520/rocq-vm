(** * Machine PMM preservation across board rounds with control frames *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessBoardInitialBare ScalarAccessBoardInitialBoundary ScalarAccessPointerMask
  ScalarAccessBoardExactPma ScalarAccessBoardMachinePmmLegalize.

Open Scope Z_scope.

Lemma scalar_board_machine_pmm_disabled_of_controls s s' :
  scalar_board_controls_preserved s s' ->
  scalar_pmm_disabled s PrivM ->
  scalar_pmm_disabled s' PrivM.
Proof.
  intros Hcontrols Hdisabled. unfold scalar_pmm_disabled in *.
  rewrite (Hcontrols (ST.R_bitvector_64 ST.mseccfg)
    ltac:(unfold scalar_board_control_registers; simpl; tauto)).
  exact Hdisabled.
Qed.

Section FramedChain.
Context `{FloatOps}.

(** Retain the full control frame supplied by a round proof. Ordinary
    clocked chains retain the counter filters only. *)
Inductive scalar_board_control_framed_macro_chain (board : VirtBoardConfig) :
    Z -> SysState -> HartState -> ST.regstate ->
    SysState -> HartState -> ST.regstate -> Prop :=
| ScalarControlFramedChainDone step_no sys h s :
    scalar_board_control_framed_macro_chain board step_no sys h s sys h s
| ScalarControlFramedChainNext step_no sys h s sys1 h1 s1 sys2 h2 s2 :
    scalar_board_macro_execution board step_no sys h s sys1 h1 s1 ->
    scalar_board_controls_preserved s s1 ->
    scalar_board_control_framed_macro_chain board (step_no + 1) sys1 h1 s1 sys2 h2 s2 ->
    scalar_board_control_framed_macro_chain board step_no sys h s sys2 h2 s2.

Theorem scalar_board_control_framed_macro_chain_sound board step_no sys h s sys' h' s' :
  scalar_board_control_framed_macro_chain board step_no sys h s sys' h' s' ->
  scalar_board_clocked_macro_chain board step_no sys h s sys' h' s' /\
  scalar_board_controls_preserved s s'.
Proof.
  intro Hchain.
  induction Hchain as
    [step_no sys h s | step_no sys h s sys1 h1 s1 sys2 h2 s2 Hhead Hframe Htail IH].
  - split; [constructor|]. intros r _. reflexivity.
  - destruct IH as (Hclocked & Hcontrols). split.
    + eapply ScalarClockedChainNext; [|exact Hclocked].
      now apply scalar_board_clocked_macro_from_controls.
    + intros r Hr. rewrite (Hcontrols r Hr). exact (Hframe r Hr).
Qed.

Corollary scalar_board_control_framed_chain_machine_pmm_disabled
    board step_no sys h s sys' h' s' :
  scalar_board_control_framed_macro_chain board step_no sys h s sys' h' s' ->
  scalar_pmm_disabled s PrivM ->
  scalar_pmm_disabled s' PrivM.
Proof.
  intros Hchain Hdisabled.
  exact (scalar_board_machine_pmm_disabled_of_controls s s'
    (proj2 (scalar_board_control_framed_macro_chain_sound _ _ _ _ _ _ _ _ Hchain)) Hdisabled).
Qed.

Corollary scalar_exact_board_control_framed_chain_reset_machine_pmm_disabled
    ram_size initial_ram disk sectors step_no sys' h' s' :
  scalar_board_control_framed_macro_chain (sail_rva20s64_board_config ram_size) step_no
    (scalar_board_reset_sys ram_size initial_ram disk sectors) scalar_board_reset_hart
    (scalar_configure_exact_board_pma ram_size (scalar_board_reset_sail_state ram_size))
    sys' h' s' ->
  scalar_pmm_disabled s' PrivM.
Proof.
  intro Hchain.
  eapply scalar_board_control_framed_chain_machine_pmm_disabled; [exact Hchain|].
  exact (scalar_exact_board_reset_machine_pmm_disabled ram_size).
Qed.

End FramedChain.
