(** * Handwritten macro step under an explicit WFI exit input *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SailBoardInputs SeqMacro SeqMacroOutcome StoreBuffer
  ScalarAccessBoardWfiExitInput.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_board_forced_wfi_exit_macro `{FloatOps} ram_size sys step_no h :
  let board := sail_rva20s64_board_config ram_size in
  let i := sail_board_macro_input ram_size sys step_no true in
  let cause := exception_code ExcIllegalInstr in
  let tval := Z_to_bv 64 0x10500073 in
  hart_wait h = true ->
  hart_priv h = PrivS ->
  bv_bit (csr_mstatus (hart_csr h)) mstatus_TW_bit = true ->
  pending_interrupts (hart_csr h) (derive_irqs board sys 0) (input_mtime i) = Z_to_bv 64 0 ->
  hart_sbuf h = [] ->
  hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
    (input_hart_irqs i) (input_mtime i) (bus_route_step board (MasterHart 0))
    h sys (mkHartMacroObservation (HTrap false cause tval) []) (apply_trap h false cause tval) sys.
Proof.
  intros board i cause tval Hwait Hpriv Htw Hidle Hempty.
  pose proof (scalar_board_forced_wfi_exit_labelled ram_size sys step_no h
    Hwait Hpriv Htw Hidle) as Hstep.
  set (after := apply_trap h false cause tval).
  assert (Hafter : hart_sbuf after = []).
  { unfold after, apply_trap.
    destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) false cause tval)
      as [[priv pc] cs]. exact Hempty. }
  assert (Hnormalize : set_sbuf after [] = after).
  { destruct after. cbn in Hafter. subst. reflexivity. }
  rewrite <- Hnormalize at 1.
  replace (@nil BusTxn) with (hart_event_txns HInternal ++ map drain_txn (hart_sbuf after))
    by (rewrite Hafter; reflexivity).
  eapply LabeledMacro with (b1 := sys).
  - exact Hempty.
  - exact Hstep.
  - constructor.
  - rewrite Hafter. constructor.
Qed.
