From Stdlib Require Import ZArith List Bool.
From stdpp Require Import base numbers bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface.

Import ListNotations.
Open Scope Z_scope.

(** * NS16550A UART (QEMU [virt] Serial Console)

    8-bit MMIO registers (relative to UART base):
    - [0] RBR (read pops RX FIFO — side effect!) / THR (write pushes TX FIFO) / DLL (DLAB=1)
    - [1] IER (bit 0: RX data ready IRQ, bit 1: THR empty IRQ) / DLM (DLAB=1)
    - [2] IIR (read) / FCR (write: bit 1 resets RX FIFO, bit 2 resets TX FIFO)
    - [3] LCR (bit 7: DLAB)
    - [4] MCR
    - [5] LSR (read: bit 0 = DR, bit 5 = THRE, bit 6 = TEMT)
    - [6] MSR
    - [7] SCR *)

Record UartState : Type := mkUartState {
  uart_rx_fifo : list byte;
  uart_tx_fifo : list byte;
  uart_ier     : byte;
  uart_lcr     : byte;
  uart_mcr     : byte;
  uart_scr     : byte;
  uart_dll     : byte;
  uart_dlm     : byte;
}.

Definition init_uart_state : UartState :=
  mkUartState [] []
    (Z_to_bv 8 0) (Z_to_bv 8 0x03) (Z_to_bv 8 0)
    (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 0).

Definition uart_dlab (st : UartState) : bool :=
  bv_bit (uart_lcr st) 7.

Definition uart_rx_ready (st : UartState) : bool :=
  match uart_rx_fifo st with [] => false | _ :: _ => true end.

Definition uart_tx_empty (st : UartState) : bool :=
  match uart_tx_fifo st with [] => true | _ :: _ => false end.

(** Combinational IRQ output line into PLIC. *)
Definition uart_irq_out (st : UartState) : bool :=
  (bv_bit (uart_ier st) 0 && uart_rx_ready st) ||
  (bv_bit (uart_ier st) 1 && uart_tx_empty st).

Definition uart_lsr (st : UartState) : byte :=
  let b0 := if uart_rx_ready st then 0x01 else 0x00 in
  let b56 := if uart_tx_empty st then 0x60 else 0x00 in
  Z_to_bv 8 (Z.lor b0 b56).

Definition uart_iir (st : UartState) : byte :=
  if bv_bit (uart_ier st) 0 && uart_rx_ready st then Z_to_bv 8 0xC4 (* RX Data Available *)
  else if bv_bit (uart_ier st) 1 && uart_tx_empty st then Z_to_bv 8 0xC2 (* THR Empty *)
  else Z_to_bv 8 0xC1 (* No interrupt pending *).

(** Read an 8-bit UART register (reading RBR at offset 0 with DLAB=0 pops RX FIFO!). *)
Definition uart_read_reg (st : UartState) (off : Z) : byte * UartState :=
  match off with
  | 0 =>
      if uart_dlab st then (uart_dll st, st)
      else
        match uart_rx_fifo st with
        | [] => (Z_to_bv 8 0, st)
        | b :: rest =>
            let st' := mkUartState rest (uart_tx_fifo st) (uart_ier st) (uart_lcr st)
                         (uart_mcr st) (uart_scr st) (uart_dll st) (uart_dlm st) in
            (b, st')
        end
  | 1 => if uart_dlab st then (uart_dlm st, st) else (uart_ier st, st)
  | 2 => (uart_iir st, st)
  | 3 => (uart_lcr st, st)
  | 4 => (uart_mcr st, st)
  | 5 => (uart_lsr st, st)
  | 6 => (Z_to_bv 8 0, st)
  | 7 => (uart_scr st, st)
  | _ => (Z_to_bv 8 0, st)
  end.

(** Write an 8-bit UART register. *)
Definition uart_write_reg (st : UartState) (off : Z) (b : byte) : UartState :=
  match off with
  | 0 =>
      if uart_dlab st then
        mkUartState (uart_rx_fifo st) (uart_tx_fifo st) (uart_ier st) (uart_lcr st)
          (uart_mcr st) (uart_scr st) b (uart_dlm st)
      else
        mkUartState (uart_rx_fifo st) (uart_tx_fifo st ++ [b]) (uart_ier st) (uart_lcr st)
          (uart_mcr st) (uart_scr st) (uart_dll st) (uart_dlm st)
  | 1 =>
      if uart_dlab st then
        mkUartState (uart_rx_fifo st) (uart_tx_fifo st) (uart_ier st) (uart_lcr st)
          (uart_mcr st) (uart_scr st) (uart_dll st) b
      else
        mkUartState (uart_rx_fifo st) (uart_tx_fifo st) (bv_and b (Z_to_bv 8 0x0F)) (uart_lcr st)
          (uart_mcr st) (uart_scr st) (uart_dll st) (uart_dlm st)
  | 2 =>
      let rx' := if bv_bit b 1 then [] else uart_rx_fifo st in
      let tx' := if bv_bit b 2 then [] else uart_tx_fifo st in
      mkUartState rx' tx' (uart_ier st) (uart_lcr st)
        (uart_mcr st) (uart_scr st) (uart_dll st) (uart_dlm st)
  | 3 =>
      mkUartState (uart_rx_fifo st) (uart_tx_fifo st) (uart_ier st) b
        (uart_mcr st) (uart_scr st) (uart_dll st) (uart_dlm st)
  | 4 =>
      mkUartState (uart_rx_fifo st) (uart_tx_fifo st) (uart_ier st) (uart_lcr st)
        b (uart_scr st) (uart_dll st) (uart_dlm st)
  | 7 =>
      mkUartState (uart_rx_fifo st) (uart_tx_fifo st) (uart_ier st) (uart_lcr st)
        (uart_mcr st) b (uart_dll st) (uart_dlm st)
  | _ => st
  end.

Inductive uart_bus_step (base size : Z) : BusSlaveRel UartState :=
| Uart_Load a k st b st' :
    let off := bv_unsigned a - base in
    bool_decide (0 <= off /\ off < size) = true ->
    uart_read_reg st off = (b, st') ->
    uart_bus_step base size (BusLoad a W1 k) st (BusOk (zext64 b)) st'

| Uart_Store a d st :
    let off := bv_unsigned a - base in
    bool_decide (0 <= off /\ off < size) = true ->
    uart_bus_step base size (BusStore a W1 d) st (BusOk (Z_to_bv 64 0))
      (uart_write_reg st off (bv_extract 0 8 d))

| Uart_Fault req st :
    (match req with
     | BusLoad a w _  =>
         let off := bv_unsigned a - base in
         w <> W1 \/ bool_decide (0 <= off /\ off < size) = false
     | BusStore a w _ =>
         let off := bv_unsigned a - base in
         w <> W1 \/ bool_decide (0 <= off /\ off < size) = false
     | BusAMO _ _ _ _ => True
     end) ->
    uart_bus_step base size req st BusFault st.

(** External environment interactions: transmit a byte out of TX FIFO, or
    receive an external byte into RX FIFO. *)
Inductive uart_env_tx : UartState -> byte -> UartState -> Prop :=
| Uart_EnvTx b rest st :
    uart_tx_fifo st = b :: rest ->
    uart_env_tx st b
      (mkUartState (uart_rx_fifo st) rest (uart_ier st) (uart_lcr st)
         (uart_mcr st) (uart_scr st) (uart_dll st) (uart_dlm st)).

Inductive uart_env_rx : UartState -> byte -> UartState -> Prop :=
| Uart_EnvRx b st :
    uart_env_rx st b
      (mkUartState (uart_rx_fifo st ++ [b]) (uart_tx_fifo st) (uart_ier st) (uart_lcr st)
         (uart_mcr st) (uart_scr st) (uart_dll st) (uart_dlm st)).
