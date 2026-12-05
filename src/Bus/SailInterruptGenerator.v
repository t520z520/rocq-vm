From Stdlib Require Import ZArith Bool.
From stdpp Require Import base bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.

Open Scope Z_scope.

(** The configured Sail simple interrupt generator, version 1.1. *)
Record SailSigState : Type := mkSailSigState {
  sail_sig_msip : bool;
  sail_sig_meip : bool;
  sail_sig_seip : bool;
  sail_sig_ssip : bool
}.

Definition init_sail_sig_state : SailSigState :=
  mkSailSigState false false false false.

Definition sail_sig_base : Z := 0x0C000000.
Definition sail_sig_size : Z := 0x20.

Definition sail_sig_platform_write (st : SailSigState) (data : word64) :
    option SailSigState :=
  (* The supported write enables are MEI, SEI, MSI and SSI. Bit 31
     supplies their new value and all other low bits are reserved. *)
  if Z.eqb (Z.land (bv_unsigned (bv_extract 0 31 data)) (Z.lnot 0xA0A)) 0 then
    let value := bv_bit data 31 in
    Some (mkSailSigState
      (if bv_bit data 3 then value else sail_sig_msip st)
      (if bv_bit data 11 then value else sail_sig_meip st)
      (if bv_bit data 9 then value else sail_sig_seip st)
      (if bv_bit data 1 then value else sail_sig_ssip st))
  else None.

Definition sail_sig_transaction (req : BusReq) (st : SailSigState) :
    BusResp * SailSigState :=
  match req with
  | BusLoad a W4 _ =>
      if range_contains sail_sig_base sail_sig_size a W4 && is_aligned a W4 then
        match bv_unsigned a - sail_sig_base with
        | 0 => (BusOk (Z_to_bv 64 0x10001), st)
        | 4 => (BusOk (Z_to_bv 64 0), st)
        | _ => (BusFault, st)
        end
      else (BusFault, st)
  | BusStore a W4 data =>
      if range_contains sail_sig_base sail_sig_size a W4 && is_aligned a W4 then
        match bv_unsigned a - sail_sig_base with
        | 0 => (BusOk (Z_to_bv 64 0), st)
        | 4 =>
            match sail_sig_platform_write st data with
            | Some st' => (BusOk (Z_to_bv 64 0), st')
            | None => (BusFault, st)
            end
        | _ => (BusFault, st)
        end
      else (BusFault, st)
  | _ => (BusFault, st)
  end.

Definition sail_sig_bus_step : BusSlaveRel SailSigState :=
  fun req st resp st' => sail_sig_transaction req st = (resp, st').
