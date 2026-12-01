From Stdlib Require Import ZArith List Bool.
From stdpp Require Import base numbers bitvector.definitions fin finite.
From RocqVM.Base Require Import Types BitOps.

Import ListNotations.
Open Scope Z_scope.

(** * 16-Entry Physical Memory Protection (PMP)

    Aligned with [config/rocq-hart.json]:
    - [count = 16], [usable_count = 16], [grain = 0]
    - Supports OFF, TOR, NA4, NAPOT
    - [pmpcfg_write_only = PMP_ClearPermissions] (R=0, W=1 clears R, W, X) *)

Definition pmp_count : nat := 16%nat.

Record PmpState : Type := mkPmpState {
  pmp_cfg  : Fin.t 16 -> bv 8;
  pmp_addr : Fin.t 16 -> word64;
}.

Definition init_pmp_state : PmpState :=
  mkPmpState (fun _ => Z_to_bv 8 0) (fun _ => Z_to_bv 64 0).

Inductive PmpAddrMode : Type :=
| PmpOFF
| PmpTOR
| PmpNA4
| PmpNAPOT.

Definition pmpcfg_mode (cfg : bv 8) : PmpAddrMode :=
  match bv_unsigned (bv_extract 3 2 cfg) with
  | 0 => PmpOFF
  | 1 => PmpTOR
  | 2 => PmpNA4
  | _ => PmpNAPOT
  end.

Definition pmpcfg_R (cfg : bv 8) : bool := bv_bit cfg 0.
Definition pmpcfg_W (cfg : bv 8) : bool := bv_bit cfg 1.
Definition pmpcfg_X (cfg : bv 8) : bool := bv_bit cfg 2.
Definition pmpcfg_L (cfg : bv 8) : bool := bv_bit cfg 7.

(** Legalize a pmpcfg byte write:
    - Bits [6:5] are reserved (read-only zero).
    - If R=0 and W=1, clear R, W, X ([PMP_ClearPermissions]). *)
Definition legalize_pmpcfg_byte (old_b new_b : bv 8) : bv 8 :=
  if pmpcfg_L old_b then old_b
  else
    let masked := bv_and new_b (Z_to_bv 8 0x9F) in
    if negb (pmpcfg_R masked) && pmpcfg_W masked then
      bv_and masked (Z_to_bv 8 0x98) (* clear bits 2:0 *)
    else
      masked.

(** Legalize a 64-bit pmpaddr write (top 10 bits are 0 for 56-bit paddr;
    writes are ignored if entry is locked or next entry is locked TOR). *)
Definition pmpaddr_locked (st : PmpState) (idx : Fin.t 16) : bool :=
  let self_l := pmpcfg_L (pmp_cfg st idx) in
  let next_tor_l :=
    match Fin.to_nat idx with
    | exist _ n _ =>
        match lt_dec (S n) 16 with
        | left Hlt =>
            let next_i := Fin.of_nat_lt Hlt in
            pmpcfg_L (pmp_cfg st next_i) &&
            match pmpcfg_mode (pmp_cfg st next_i) with
            | PmpTOR => true
            | _ => false
            end
        | right _ => false
        end
    end
  in
  self_l || next_tor_l.

Definition legalize_pmpaddr (v : word64) : word64 :=
  bv_and v (Z_to_bv 64 0x003FFFFFFFFFFFFF). (* bits [53:0] for 56-bit paddr *)

(** Count trailing ones of a 54-bit NAPOT pmpaddr (to compute size = 2^(ctz+3)). *)
Fixpoint count_trailing_ones (fuel : nat) (z : Z) : Z :=
  match fuel with
  | O => 0
  | S fuel' =>
      if Z.testbit z 0 then 1 + count_trailing_ones fuel' (Z.shiftr z 1)
      else 0
  end.

(** Compute half-open physical address range [lo, hi) for PMP entry [idx]. *)
Definition pmp_entry_range (st : PmpState) (idx : Fin.t 16) : option (Z * Z) :=
  let cfg := pmp_cfg st idx in
  let a := bv_unsigned (pmp_addr st idx) in
  match pmpcfg_mode cfg with
  | PmpOFF => None
  | PmpTOR =>
      let lo :=
        match Fin.to_nat idx with
        | exist _ O _ => 0
        | exist _ (S m) Hlt =>
            let Hprev : (m < 16)%nat := Nat.lt_trans m (S m) 16 (Nat.lt_succ_diag_r m) Hlt in
            Z.shiftl (bv_unsigned (pmp_addr st (Fin.of_nat_lt Hprev))) 2
        end
      in
      let hi := Z.shiftl a 2 in
      if bool_decide (lo < hi) then Some (lo, hi) else None
  | PmpNA4 =>
      let lo := Z.shiftl a 2 in
      Some (lo, lo + 4)
  | PmpNAPOT =>
      let k := count_trailing_ones 54 a in
      let base := Z.shiftl (Z.land a (Z.lnot (Z.ones k))) 2 in
      let size := 2 ^ (k + 3) in
      Some (base, base + size)
  end.

Inductive PmpMatch : Type :=
| PmpNoMatch
| PmpPartialMatch
| PmpFullMatch.

Definition pmp_match_range (range : option (Z * Z)) (addr : Z) (len : Z) : PmpMatch :=
  match range with
  | None => PmpNoMatch
  | Some (lo, hi) =>
      let end_a := addr + len in
      if bool_decide (end_a <= lo \/ hi <= addr) then PmpNoMatch
      else if bool_decide (lo <= addr /\ end_a <= hi) then PmpFullMatch
      else PmpPartialMatch
  end.

Definition pmp_perm_ok (cfg : bv 8) (acc : AccessType) : bool :=
  match acc with
  | AccFetch => pmpcfg_X cfg
  | AccLoad  => pmpcfg_R cfg
  | AccStore => pmpcfg_W cfg
  | AccAMO   => pmpcfg_R cfg && pmpcfg_W cfg
  end.

(** Check PMP access across entries 0..15 in priority order (lowest index wins). *)
Fixpoint pmp_check_loop
    (st : PmpState) (priv : PrivilegeMode) (addr len : Z) (acc : AccessType)
    (indices : list (Fin.t 16)) : bool :=
  match indices with
  | [] =>
      (* Default when no entry matches: M-mode allowed, S/U denied. *)
      match priv with
      | PrivM => true
      | PrivS | PrivU => false
      end
  | i :: rest =>
      match pmp_match_range (pmp_entry_range st i) addr len with
      | PmpNoMatch => pmp_check_loop st priv addr len acc rest
      | PmpPartialMatch => false
      | PmpFullMatch =>
          let cfg := pmp_cfg st i in
          match priv with
          | PrivM =>
              if pmpcfg_L cfg then pmp_perm_ok cfg acc else true
          | PrivS | PrivU =>
              pmp_perm_ok cfg acc
          end
      end
  end.

Definition all_pmp_indices : list (Fin.t 16) :=
  enum (Fin.t 16).

Definition pmp_check
    (st : PmpState) (priv : PrivilegeMode) (addr : paddr) (w : AccessWidth)
    (acc : AccessType) : bool :=
  pmp_check_loop st priv (bv_unsigned addr) (width_bytes_Z w) acc all_pmp_indices.
