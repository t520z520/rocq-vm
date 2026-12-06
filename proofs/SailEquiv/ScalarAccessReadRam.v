(** * Typed RAM responses for all ordinary scalar read sizes *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamWriteAdapter
  SailPhysicalBus SailScalarPhysicalBus SailByteAssembly Bitfield.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_ram_read_request (pa : paddr) (bytes : nat) : SI.MemReq.t :=
  SI.MemReq.make (ST.AK_Read (ST.Read_plain, ST.Load ST.Data)) pa tt (N.of_nat bytes) 0%N.

Definition scalar_ram_read_payload (ram : RamState) (pa : paddr) (bytes : nat)
    : mword (8 * Z.of_nat bytes) :=
  Z_to_bv _ (little_endian_to_bv 8 (mem_read_bytes ram pa bytes)).

Local Lemma scalar_ram_read_request_address pa bytes :
  ram_address (scalar_ram_read_request pa bytes) = pa.
Proof.
  unfold ram_address, scalar_ram_read_request. cbn [SI.MemReq.address].
  apply Z_to_bv_bv_unsigned.
Qed.

Lemma scalar_ram_read_effect cfg s mem pa bytes :
  (1 <= bytes <= 8)%nat ->
  sail_physical_byte_range (vb_ram_base cfg) (vb_ram_size cfg) pa bytes = true ->
  sail_scalar_physical_effects cfg _ (SI.MemRead (scalar_ram_read_request pa bytes)) (s, mem) =
    Some (inl (Z_to_bv _ (little_endian_to_bv 8
      (mem_read_bytes (sail_main_ram mem) pa bytes)), Z_to_bv _ 0), (s, mem)).
Proof.
  intros Hbytes Hrange.
  pose proof (scalar_ram_read_request_address pa bytes) as Haddr.
  destruct bytes as [|[|[|[|[|[|[|[|[|bytes]]]]]]]]]; try lia.
  all: lazymatch goal with
    | |- _ _ _ (SI.MemRead (scalar_ram_read_request _ ?n)) _ = ?rhs =>
      first [
        rewrite (sail_nonstandard_scalar_load_ram cfg s mem (scalar_ram_read_request pa n) n)
          by (first [reflexivity | now rewrite Haddr]);
        now rewrite Haddr
      | let w := eval cbv in (match n with 1%nat => W1 | 2%nat => W2 | 4%nat => W4 | _ => W8 end) in
        change (sail_physical_effects cfg _ (SI.MemRead (scalar_ram_read_request pa n)) (s, mem) = rhs);
        rewrite (sail_physical_load_ram cfg s mem _ w RData false);
          [now rewrite Haddr | reflexivity | reflexivity | now rewrite Haddr] ]
    end.
Qed.

Local Ltac scalar_byte_updates bits count word :=
  lazymatch count with
  | O => constr:(Sail.zeros' bits)
  | S ?previous =>
    let data := scalar_byte_updates bits previous word in
    let low := eval vm_compute in (8 * Z.of_nat previous) in
    let high := eval vm_compute in (low + 7) in
    let at_bit := eval vm_compute in (Z.to_N low) in
    constr:(@update_subrange_vec_dec bits data high low (bv_extract at_bit 8 word))
  end.

Local Ltac scalar_retain_low_fields total remaining high :=
  lazymatch remaining with
  | O => idtac
  | S ?rest =>
    let low := eval vm_compute in ((total - high)%N) in
    rewrite (extract_concat_low high low), extract_all by (vm_compute; congruence);
    let next := eval vm_compute in ((high + 8)%N) in
    scalar_retain_low_fields total rest next
  end.

Local Ltac scalar_join_byte_fields remaining low :=
  lazymatch remaining with
  | O => idtac
  | S ?rest =>
    rewrite <- (extract_join 8 low 0);
    let next := eval vm_compute in ((low + 8)%N) in
    scalar_join_byte_fields rest next
  end.

Lemma sail_from_bytes_le_scalar_count bytes :
  (1 <= bytes <= 8)%nat ->
  forall value : Z,
  Sail.from_bytes_le (Z.of_nat bytes)
    (@ST.Defs.bytes_of_bv (Z.of_nat bytes) (Z_to_bv _ value)) = Z_to_bv _ value.
Proof.
  intros Hbytes value.
  destruct bytes as [|[|[|[|[|[|[|[|[|bytes]]]]]]]]]; try lia.
  all: lazymatch goal with
    | |- Sail.from_bytes_le ?n (@ST.Defs.bytes_of_bv _ ?word) = ?rhs =>
      let count := eval vm_compute in (Z.to_nat n) in
      let remaining := eval vm_compute in (Nat.pred count) in
      let bits := eval vm_compute in (8 * n) in
      let total := eval vm_compute in (Z.to_N bits) in
      let updates := scalar_byte_updates bits count word in
      change (updates = rhs);
      unfold update_subrange_vec_dec;
      rewrite !autocast_refl; unfold to_word_idx;
      rewrite !MachineWord.cast_idx_refl;
      unfold MachineWord.update_slice, MachineWord.slice;
      rewrite SailByteAssembly.concat_zero_hi;
      scalar_retain_low_fields total remaining 8%N;
      rewrite SailByteAssembly.concat_zero_lo;
      scalar_join_byte_fields remaining 8%N;
      first [reflexivity | apply extract_all]
    end.
Qed.

Theorem sail_read_scalar_ram_from_bytes cfg s mem pa bytes :
  (1 <= bytes <= 8)%nat ->
  sail_physical_byte_range (vb_ram_base cfg) (vb_ram_size cfg) pa bytes = true ->
  exists trace, sail_run (sail_scalar_physical_effects cfg)
    (Sail.read_ram ST.Read_plain (ST.Load ST.Data) (ST.Physaddr pa) (Z.of_nat bytes) false)
    (s, mem) (scalar_ram_read_payload (sail_main_ram mem) pa bytes, tt) (s, mem) trace.
Proof.
  intros Hbytes Hrange.
  pose proof (sail_from_bytes_le_scalar_count bytes Hbytes) as Hroundtrip.
  pose proof (scalar_ram_read_effect cfg s mem pa bytes Hbytes Hrange) as Hhandle.
  destruct bytes as [|[|[|[|[|[|[|[|[|bytes]]]]]]]]]; try lia.
  all: unfold Sail.read_ram, Sail.__id; eexists; econstructor; [exact Hhandle |].
  all: cbn beta iota zeta; unfold scalar_ram_read_payload; rewrite Hroundtrip; constructor.
Qed.
