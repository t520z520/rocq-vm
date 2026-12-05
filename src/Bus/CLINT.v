From Stdlib Require Import ZArith List Bool.
From stdpp Require Import base numbers bitvector.definitions gmap.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface.

Open Scope Z_scope.

(** * Core-Local Interruptor (CLINT)

    Standard QEMU [virt] CLINT register map (relative to CLINT base):
    - [0x0000 + 4 * hid] : [msip[hid]] (32-bit, bit 0 writable)
    - [0x4000 + 8 * hid] : [mtimecmp[hid]] (64-bit RW)
    - [0xBFF8]           : [mtime] (64-bit RW) *)

Record ClintState : Type := mkClintState {
  clint_msip_map     : gmap nat bool;
  clint_mtimecmp_map : gmap nat word64;
  clint_mtime        : word64;
}.

Definition init_clint_state : ClintState :=
  mkClintState ∅ ∅ (Z_to_bv 64 0).

Definition clint_get_msip (st : ClintState) (hid : nat) : bool :=
  default false (clint_msip_map st !! hid).

Definition clint_get_mtimecmp (st : ClintState) (hid : nat) : word64 :=
  default (Z_to_bv 64 (-1)) (clint_mtimecmp_map st !! hid).

(** Combinational timer interrupt output: [mtime >= mtimecmp[hid]] (unsigned). *)
Definition clint_get_mtip (st : ClintState) (hid : nat) : bool :=
  bool_decide (bv_unsigned (clint_get_mtimecmp st hid) <= bv_unsigned (clint_mtime st)).

Definition clint_tick (st : ClintState) : ClintState :=
  mkClintState
    (clint_msip_map st)
    (clint_mtimecmp_map st)
    (bv_add_Z (clint_mtime st) 1).

Definition clint_read_reg (num_harts : nat) (st : ClintState) (off : Z) (w : AccessWidth) : option word64 :=
  if bool_decide (0 <= off < 0x4000 /\ off `mod` 4 = 0) && bool_decide (w = W4) then
    let hid := Z.to_nat (off / 4) in
    if Nat.ltb hid num_harts then
      Some (bool_to_bv 64 (clint_get_msip st hid))
    else Some (Z_to_bv 64 0)
  else if bool_decide (0x4000 <= off < 0xBFF8 /\ off `mod` 8 = 0) && bool_decide (w = W8) then
    let hid := Z.to_nat ((off - 0x4000) / 8) in
    if Nat.ltb hid num_harts then Some (clint_get_mtimecmp st hid)
    else Some (Z_to_bv 64 0)
  else if bool_decide (0x4000 <= off < 0xBFF8 /\ off `mod` 4 = 0) && bool_decide (w = W4) then
    let hid := Z.to_nat ((off - 0x4000) / 8) in
    let v := if Nat.ltb hid num_harts then clint_get_mtimecmp st hid else Z_to_bv 64 0 in
    if bool_decide ((off - 0x4000) `mod` 8 = 0) then Some (zext64 (bv_extract 0 32 v))
    else Some (zext64 (bv_extract 32 32 v))
  else if bool_decide (off = 0xBFF8) && bool_decide (w = W8) then
    Some (clint_mtime st)
  else if bool_decide (off = 0xBFF8) && bool_decide (w = W4) then
    Some (zext64 (bv_extract 0 32 (clint_mtime st)))
  else if bool_decide (off = 0xBFFC) && bool_decide (w = W4) then
    Some (zext64 (bv_extract 32 32 (clint_mtime st)))
  else Some (Z_to_bv 64 0).

Definition clint_write_reg
    (num_harts : nat) (st : ClintState) (off : Z) (w : AccessWidth) (d : word64) : ClintState :=
  if bool_decide (0 <= off < 0x4000 /\ off `mod` 4 = 0) && bool_decide (w = W4) then
    let hid := Z.to_nat (off / 4) in
    if Nat.ltb hid num_harts then
      mkClintState (<[hid := bv_bit d 0]> (clint_msip_map st))
        (clint_mtimecmp_map st) (clint_mtime st)
    else st
  else if bool_decide (0x4000 <= off < 0xBFF8 /\ off `mod` 8 = 0) && bool_decide (w = W8) then
    let hid := Z.to_nat ((off - 0x4000) / 8) in
    if Nat.ltb hid num_harts then
      mkClintState (clint_msip_map st)
        (<[hid := d]> (clint_mtimecmp_map st)) (clint_mtime st)
    else st
  else if bool_decide (0x4000 <= off < 0xBFF8 /\ off `mod` 4 = 0) && bool_decide (w = W4) then
    let hid := Z.to_nat ((off - 0x4000) / 8) in
    if Nat.ltb hid num_harts then
      let old_v := clint_get_mtimecmp st hid in
      let new_v :=
        if bool_decide ((off - 0x4000) `mod` 8 = 0) then bv_set_field old_v 0 (bv_extract 0 32 d)
        else bv_set_field old_v 32 (bv_extract 0 32 d)
      in
      mkClintState (clint_msip_map st)
        (<[hid := new_v]> (clint_mtimecmp_map st)) (clint_mtime st)
    else st
  else if bool_decide (off = 0xBFF8) && bool_decide (w = W8) then
    mkClintState (clint_msip_map st) (clint_mtimecmp_map st) d
  else if bool_decide (off = 0xBFF8) && bool_decide (w = W4) then
    let new_v := bv_set_field (clint_mtime st) 0 (bv_extract 0 32 d) in
    mkClintState (clint_msip_map st) (clint_mtimecmp_map st) new_v
  else if bool_decide (off = 0xBFFC) && bool_decide (w = W4) then
    let new_v := bv_set_field (clint_mtime st) 32 (bv_extract 0 32 d) in
    mkClintState (clint_msip_map st) (clint_mtimecmp_map st) new_v
  else st.

Inductive clint_bus_step (base size : Z) (num_harts : nat) : BusSlaveRel ClintState :=
| Clint_Load a w k st v :
    let off := bv_unsigned a - base in
    bool_decide (0 <= off /\ off + width_bytes_Z w <= size) = true ->
    clint_read_reg num_harts st off w = Some v ->
    clint_bus_step base size num_harts (BusLoad a w k) st (BusOk v) st

| Clint_Store a w d st :
    let off := bv_unsigned a - base in
    bool_decide (0 <= off /\ off + width_bytes_Z w <= size) = true ->
    clint_bus_step base size num_harts (BusStore a w d) st (BusOk (Z_to_bv 64 0))
      (clint_write_reg num_harts st off w d)

| Clint_Fault req st :
    (match req with
     | BusLoad a w _  =>
         let off := bv_unsigned a - base in
         bool_decide (0 <= off /\ off + width_bytes_Z w <= size) = false \/
         clint_read_reg num_harts st off w = None
     | BusStore a w _ =>
         let off := bv_unsigned a - base in
         bool_decide (0 <= off /\ off + width_bytes_Z w <= size) = false
     | BusAMO _ _ _ _ => True
     end) ->
    clint_bus_step base size num_harts req st BusFault st.

Inductive ClintProfile :=
| ClintQemuVirt
| ClintSailHartZero.

(* The single-hart Sail device exposes only its own MSIP and MTIMECMP.
   W8 MSIP uses the same addressed bit as W4. Check the original width
   against the aperture before selecting the register access width. *)
Definition sail_clint_register_width (size off : Z) (w : AccessWidth) : option AccessWidth :=
  if bool_decide (0 <= off /\ off + width_bytes_Z w <= size) then
    match off, w with
    | 0, W4 | 0, W8 => Some W4
    | 0x4000, W4 | 0x4004, W4 | 0xBFF8, W4 | 0xBFFC, W4 => Some W4
    | 0x4000, W8 | 0xBFF8, W8 => Some W8
    | _, _ => None
    end
  else None.

Definition sail_clint_transaction (base size : Z) (req : BusReq) (st : ClintState)
    : BusResp * ClintState :=
  match req with
  | BusLoad a w _ =>
      let off := bv_unsigned a - base in
      match sail_clint_register_width size off w with
      | Some reg_width =>
          match clint_read_reg 1 st off reg_width with
          | Some v => (BusOk v, st)
          | None => (BusFault, st)
          end
      | None => (BusFault, st)
      end
  | BusStore a w d =>
      let off := bv_unsigned a - base in
      match sail_clint_register_width size off w with
      | Some reg_width => (BusOk (Z_to_bv 64 0), clint_write_reg 1 st off reg_width d)
      | None => (BusFault, st)
      end
  | BusAMO _ _ _ _ => (BusFault, st)
  end.

Definition clint_profile_step (profile : ClintProfile) (base size : Z) (num_harts : nat)
    : BusSlaveRel ClintState :=
  match profile with
  | ClintQemuVirt => clint_bus_step base size num_harts
  | ClintSailHartZero => fun req st resp st' => sail_clint_transaction base size req st = (resp, st')
  end.
