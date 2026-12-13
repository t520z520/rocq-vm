(** What does observing one byte on the serial port tell us?
    The environment can remove a byte from the UART queue, but cannot
    change RAM or advance a hart in that same system transition. *)
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.

Lemma uart_tx_frame `{FloatOps} board before b after :
  sys_step board before (EvUartTx b) after ->
  vb_sail_profile board = false /\
  sys_ram after = sys_ram before /\
  sys_harts after = sys_harts before.
Proof.
  intro step. inversion step. subst. repeat split; auto.
Qed.

Print Assumptions uart_tx_frame.
