From Stdlib Require Import ZArith List Bool.
From stdpp Require Import base numbers bitvector.definitions gmap.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface.

Import ListNotations.
Open Scope Z_scope.

(** * Platform-Level Interrupt Controller (PLIC)

    Standard QEMU [virt] PLIC register map (32-bit accesses, 31 sources 1..31):
    - [0x000000 + 4 * src]       : Interrupt source priority (1..31, 3-bit priority 0..7)
    - [0x001000]                 : Pending bits (read-only bitmask)
    - [0x002000 + 0x80 * ctx]    : Enable bits for context [ctx]
    - [0x200000 + 0x1000 * ctx]  : Priority threshold for context [ctx]
    - [0x200004 + 0x1000 * ctx]  : Claim (read with side effect!) / Complete (write)

    Context mapping on QEMU [virt]:
    - [ctx = 2 * hid]     : Hart [hid] M-mode external interrupt ([MEIP])
    - [ctx = 2 * hid + 1] : Hart [hid] S-mode external interrupt ([SEIP]) *)

Definition plic_max_sources : nat := 32%nat.

Record PlicState : Type := mkPlicState {
  plic_priority  : gmap nat Z;      (* source id -> priority 0..7 *)
  plic_pending   : word32;          (* bit [src] = pending *)
  plic_claimed   : word32;          (* bit [src] = in-service (claimed) *)
  plic_enable    : gmap nat word32; (* ctx -> 32-bit enable mask *)
  plic_threshold : gmap nat Z;      (* ctx -> threshold 0..7 *)
}.

Definition init_plic_state : PlicState :=
  mkPlicState ∅ (Z_to_bv 32 0) (Z_to_bv 32 0) ∅ ∅.

Definition plic_get_prio (st : PlicState) (src : nat) : Z :=
  if Nat.eqb src 0 then 0 else default 0 (plic_priority st !! src).

Definition plic_get_enable (st : PlicState) (ctx : nat) : word32 :=
  default (Z_to_bv 32 0) (plic_enable st !! ctx).

Definition plic_get_threshold (st : PlicState) (ctx : nat) : Z :=
  default 0 (plic_threshold st !! ctx).

(** Latch external device IRQ lines into [plic_pending] (ignoring sources
    currently in-service in [plic_claimed]). *)
Definition plic_latch_sources (st : PlicState) (active_mask : word32) : PlicState :=
  let new_pend := bv_and (bv_or (plic_pending st) active_mask) (bv_not (plic_claimed st)) in
  let new_pend' := bv_set_bit new_pend 0 false in (* source 0 never pending *)
  mkPlicState (plic_priority st) new_pend' (plic_claimed st) (plic_enable st) (plic_threshold st).

(** Find highest-priority enabled pending source for context [ctx] strictly
    exceeding [plic_threshold ctx] (lowest source ID breaks ties). *)
Fixpoint plic_best_source_aux
    (st : PlicState) (ctx : nat) (srcs : list nat) (best_id : nat) (best_prio : Z) : nat :=
  match srcs with
  | [] => best_id
  | src :: rest =>
      let is_pend := bv_bit (plic_pending st) (N.of_nat src) in
      let is_en   := bv_bit (plic_get_enable st ctx) (N.of_nat src) in
      let prio    := plic_get_prio st src in
      if is_pend && is_en && bool_decide (prio > best_prio) then
        plic_best_source_aux st ctx rest src prio
      else
        plic_best_source_aux st ctx rest best_id best_prio
  end.

Definition plic_best_source (st : PlicState) (ctx : nat) : nat :=
  plic_best_source_aux st ctx (seq 1 31) 0%nat (plic_get_threshold st ctx).

(** Combinational external interrupt output line for context [ctx]. *)
Definition plic_irq_out (st : PlicState) (ctx : nat) : bool :=
  negb (Nat.eqb (plic_best_source st ctx) 0%nat).

(** Perform a PLIC 32-bit register read (note: reading [claim] mutates state!). *)
Definition plic_read_reg (st : PlicState) (off : Z) : word64 * PlicState :=
  if bool_decide (4 <= off < 128 /\ off `mod` 4 = 0) then
    let src := Z.to_nat (off / 4) in
    (Z_to_bv 64 (plic_get_prio st src), st)
  else if bool_decide (off = 0x1000) then
    (zext64 (plic_pending st), st)
  else if bool_decide (0x2000 <= off < 0x200000 /\ (off - 0x2000) `mod` 0x80 = 0) then
    let ctx := Z.to_nat ((off - 0x2000) / 0x80) in
    (zext64 (plic_get_enable st ctx), st)
  else if bool_decide (0x200000 <= off < 0x4000000) then
    let ctx := Z.to_nat ((off - 0x200000) / 0x1000) in
    let reg := (off - 0x200000) `mod` 0x1000 in
    if bool_decide (reg = 0) then
      (Z_to_bv 64 (plic_get_threshold st ctx), st)
    else if bool_decide (reg = 4) then
      (* CLAIM: atomically return best source, clear pending, mark claimed *)
      let best := plic_best_source st ctx in
      if Nat.eqb best 0%nat then (Z_to_bv 64 0, st)
      else
        let pend' := bv_set_bit (plic_pending st) (N.of_nat best) false in
        let clm'  := bv_set_bit (plic_claimed st) (N.of_nat best) true in
        let st'   := mkPlicState (plic_priority st) pend' clm' (plic_enable st) (plic_threshold st) in
        (Z_to_bv 64 (Z.of_nat best), st')
    else (Z_to_bv 64 0, st)
  else (Z_to_bv 64 0, st).

(** Perform a PLIC 32-bit register write. *)
Definition plic_write_reg (st : PlicState) (off : Z) (d : word64) : PlicState :=
  if bool_decide (4 <= off < 128 /\ off `mod` 4 = 0) then
    let src := Z.to_nat (off / 4) in
    let prio := bv_unsigned (bv_extract 0 3 d) in
    mkPlicState (<[src := prio]> (plic_priority st))
      (plic_pending st) (plic_claimed st) (plic_enable st) (plic_threshold st)
  else if bool_decide (0x2000 <= off < 0x200000 /\ (off - 0x2000) `mod` 0x80 = 0) then
    let ctx := Z.to_nat ((off - 0x2000) / 0x80) in
    let mask := bv_set_bit (bv_extract 0 32 d) 0 false in
    mkPlicState (plic_priority st) (plic_pending st) (plic_claimed st)
      (<[ctx := mask]> (plic_enable st)) (plic_threshold st)
  else if bool_decide (0x200000 <= off < 0x4000000) then
    let ctx := Z.to_nat ((off - 0x200000) / 0x1000) in
    let reg := (off - 0x200000) `mod` 0x1000 in
    if bool_decide (reg = 0) then
      let thr := bv_unsigned (bv_extract 0 3 d) in
      mkPlicState (plic_priority st) (plic_pending st) (plic_claimed st)
        (plic_enable st) (<[ctx := thr]> (plic_threshold st))
    else if bool_decide (reg = 4) then
      (* COMPLETE: clear claimed bit for source [d] *)
      let src := Z.to_nat (bv_unsigned (bv_extract 0 32 d)) in
      if (Nat.ltb 0 src && Nat.ltb src 32)%bool then
        let clm' := bv_set_bit (plic_claimed st) (N.of_nat src) false in
        mkPlicState (plic_priority st) (plic_pending st) clm' (plic_enable st) (plic_threshold st)
      else st
    else st
  else st.

Inductive plic_bus_step (base size : Z) : BusSlaveRel PlicState :=
| Plic_Load a k st v st' :
    let off := bv_unsigned a - base in
    bool_decide (0 <= off /\ off + 4 <= size /\ off `mod` 4 = 0) = true ->
    plic_read_reg st off = (v, st') ->
    plic_bus_step base size (BusLoad a W4 k) st (BusOk v) st'

| Plic_Store a d st :
    let off := bv_unsigned a - base in
    bool_decide (0 <= off /\ off + 4 <= size /\ off `mod` 4 = 0) = true ->
    plic_bus_step base size (BusStore a W4 d) st (BusOk (Z_to_bv 64 0))
      (plic_write_reg st off d)

| Plic_Fault req st :
    (match req with
     | BusLoad a w _ =>
         let off := bv_unsigned a - base in
         w <> W4 \/ bool_decide (0 <= off /\ off + 4 <= size /\ off `mod` 4 = 0) = false
     | BusStore a w _ =>
         let off := bv_unsigned a - base in
         w <> W4 \/ bool_decide (0 <= off /\ off + 4 <= size /\ off `mod` 4 = 0) = false
     | BusAMO _ _ _ _ => True
     end) ->
    plic_bus_step base size req st BusFault st.
