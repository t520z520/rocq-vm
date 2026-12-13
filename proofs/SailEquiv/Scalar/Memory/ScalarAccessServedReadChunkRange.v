(** * RAM containment of served scalar read chunks *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus ScalarAccessSourceGeometry.

Open Scope Z_scope.

Lemma scalar_served_read_chunks_in_ram base size sbuf checks reads bytes ram :
  scalar_read_chunks sbuf checks reads (inl bytes) ->
  bus_txns_step (ram_bus_step base size) reads ram ram ->
  Forall (fun '(addr, w, _) => range_contains base size addr w = true) checks.
Proof.
  intro Hchunks.
  remember (inl bytes) as result eqn:Hresult in Hchunks.
  revert bytes Hresult.
  induction Hchunks as [| pa w rest | pa w rest | pa w rest value txns result Hnext IH];
    intros expected Hresult Hbus; try discriminate.
  - constructor.
  - destruct result as [tail|fault]; cbn in Hresult; [|discriminate].
    inversion Hbus as [|req resp suffix initial middle final Hfirst Htail]; subst.
    assert (Hsame : middle = ram) by (inversion Hfirst; reflexivity).
    subst middle. constructor.
    + inversion Hfirst; subst; assumption.
    + exact (IH tail eq_refl Htail).
Qed.

Local Lemma scalar_physical_check_in_ram_at base size cs eff acc pa len attrs i :
  Forall (fun '(addr, w, _) => range_contains base size addr w = true)
    (scalar_physical_checks cs eff acc pa len attrs) ->
  (i < len / width_bytes (scalar_uniform_width pa len))%nat ->
  let w := scalar_uniform_width pa len in
  range_contains base size (bv_add_Z pa (Z.of_nat (i * width_bytes w))) w = true.
Proof.
  intros Hall Hi w.
  unfold scalar_physical_checks in Hall. rewrite Forall_map, Forall_forall in Hall.
  apply (Hall i). apply in_seq. lia.
Qed.

Theorem scalar_served_physical_read_in_board_ram ram_size cs eff acc pa len attrs sbuf reads bytes ram :
  let board := sail_rva20s64_board_config ram_size in
  0 < ram_size <= 2^31 ->
  (1 <= len <= 8)%nat ->
  scalar_read_chunks sbuf (scalar_physical_checks cs eff acc pa len attrs) reads (inl bytes) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) reads ram ram ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true.
Proof.
  intros board Hsize Hlen Hchunks Hbus.
  change (bus_txns_step (ram_bus_step 0x80000000 ram_size) reads ram ram) in Hbus.
  change (sail_physical_byte_range 0x80000000 ram_size pa len = true).
  pose proof (scalar_served_read_chunks_in_ram _ _ _ _ _ _ _ Hchunks Hbus) as Hall.
  set (w := scalar_uniform_width pa len).
  set (n := width_bytes w).
  set (count := (len / n)%nat).
  assert (Hcover : (count * n = len)%nat) by exact (scalar_uniform_width_covers pa len).
  assert (Hcount : (0 < count)%nat) by nia.
  assert (Hlast_index : (Nat.pred count < count)%nat) by lia.
  assert (Hlast_cover : ((Nat.pred count * n) + n = len)%nat).
  { assert (Hsucc : S (Nat.pred count) = count) by lia.
    rewrite <- Hsucc in Hcover at 1. cbn [Nat.mul] in Hcover. lia. }
  pose proof (scalar_physical_check_in_ram_at _ _ _ _ _ _ _ _ 0%nat Hall Hcount) as Hfirst.
  pose proof (scalar_physical_check_in_ram_at _ _ _ _ _ _ _ _ (Nat.pred count) Hall Hlast_index)
    as Hlast.
  change (range_contains 0x80000000 ram_size (bv_add_Z pa 0) w = true) in Hfirst.
  rewrite bv_add_Z_0 in Hfirst.
  change (range_contains 0x80000000 ram_size
    (bv_add_Z pa (Z.of_nat (Nat.pred count * n))) w = true) in Hlast.
  unfold range_contains in Hfirst, Hlast.
  apply bool_decide_eq_true_1 in Hfirst as [Hlo Hfirst_end].
  apply bool_decide_eq_true_1 in Hlast as [_ Hlast_end].
  change (bv_unsigned pa + Z.of_nat n <= 0x80000000 + ram_size) in Hfirst_end.
  change (bv_unsigned (bv_add_Z pa (Z.of_nat (Nat.pred count * n))) + Z.of_nat n
    <= 0x80000000 + ram_size) in Hlast_end.
  apply (f_equal Z.of_nat) in Hlast_cover. rewrite Nat2Z.inj_add in Hlast_cover.
  rewrite bv_add_Z_unsigned, bv_wrap_small in Hlast_end.
  2: { change (0 <= bv_unsigned pa + Z.of_nat (Nat.pred count * n) <
        18446744073709551616). lia. }
  unfold sail_physical_byte_range. apply bool_decide_true. split; lia.
Qed.
