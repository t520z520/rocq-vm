From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  RamReadAdapter SailPlainRamRead RamChunks SailCheckedRamRead.

Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(* ========================================================================= *)
(* Misaligned W2: the odd-address split decisions                            *)

(* The concrete odd-address fact used by the generated [split_access]:
   bit 0 is set, so [count_trailing_zeros] stops at zero.  This is a
   symbolic evaluation of the generated trailing-zero scan, not a concrete
   address computation. *)
Lemma mem_misaligned_bit0_odd (pa : paddr) :
  Z.rem (bv_unsigned pa) 2 = 1 ->
  @eq_vec 1 (@access_vec_dec 64 pa 0) (mword_of_int 1) = true.
Proof.
  intro Hodd.
  change (@eq_vec 1 (bv_extract 0 1 pa) (Z_to_bv 1 1) = true).
  apply eq_vec_true_iff.
  apply bv_eq.
  rewrite bv_extract_unsigned, Z.shiftr_0_r.
  unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 1) with 2.
  change (bv_unsigned (Z_to_bv 1 1)) with 1.
  rewrite Z.rem_mod_nonneg in Hodd by (pose proof (bv_unsigned_in_range 64 pa); lia).
  rewrite Hodd. reflexivity.
Qed.

Local Lemma mem_misaligned_foreach_63_zero (body : Z -> Z -> Z) (vars : Z) :
  (forall r, body 0 r = 0) ->
  foreach_Z_down' (64 - 1) 0 1 0 64 vars body = 0.
Proof. intros H. vm_compute. apply H. Qed.

Lemma mem_misaligned_ctz_odd (pa : paddr) :
  Z.rem (bv_unsigned pa) 2 = 1 ->
  @count_trailing_zeros 64 pa = 0.
Proof.
  intro Hodd.
  assert (Hb : @eq_vec 1 (@access_vec_dec 64 pa 0) (mword_of_int 1) = true)
    by (apply mem_misaligned_bit0_odd; exact Hodd).
  unfold count_trailing_zeros, foreach_Z_down.
  cbn [Z.abs_nat].
  change (S (Z.abs_nat (64 - 1 - 0))) with 64%nat.
  eapply mem_misaligned_foreach_63_zero.
  intro r.
  change ((if @eq_vec 1 (@access_vec_dec 64 pa 0) (mword_of_int 1) then 0 else r) = 0).
  rewrite Hb. reflexivity.
Qed.

(* ========================================================================= *)

(* The generated Sail [split_access] uses [count_trailing_zeros] rather than
   an explicit remainder test.  Keep that fact explicit; the lemma
   [mem_misaligned_ctz_odd] below discharges it from oddness. *)
Lemma mem_misaligned_split_access_w2_of_ctz (pa : paddr) :
  @count_trailing_zeros 64 pa = 0 ->
  @Sail.split_access 64 pa 2 = ST.returnM (2, 1).
Proof.
  intro Hctz.
  unfold Sail.split_access.
  cbn beta iota zeta.
  change (@count_trailing_zeros 13 (Sail.to_bits (12 + 1) 2)) with 1%Z.
  rewrite Hctz.
  change (Z.min 0 1) with 0.
  change (pow2 0) with 1.
  change (2 / 1) with 2.
  change (2 =? 2 * 1) with true.
  cbn beta iota zeta.
  reflexivity.
Qed.

Lemma mem_misaligned_split_access_w2_odd (pa : paddr) :
  Z.rem (bv_unsigned pa) 2 = 1 ->
  @Sail.split_access 64 pa 2 = ST.returnM (2, 1).
Proof.
  intro Hodd. apply mem_misaligned_split_access_w2_of_ctz,
    mem_misaligned_ctz_odd, Hodd.
Qed.

Lemma mem_misaligned_allowed_w2_exp0 (addr : mword 64) :
  Sail.allowed_misaligned addr 2 0 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma mem_misaligned_split_misaligned_w2_of_ctz (pa : paddr) :
  Z.rem (bv_unsigned pa) 2 = 1 ->
  @count_trailing_zeros 64 pa = 0 ->
  Sail.split_misaligned (ST.Physaddr pa) 2 0 ST.CanSplit = ST.returnM (2, 1).
Proof.
  intros Hodd Hctz.
  unfold Sail.split_misaligned.
  change (if 64 =? 32 then 34 else 64) with 64.
  cbn [Z.eqb orb].
  change (Instances.generic_eq ST.CanSplit ST.CannotSplit) with false.
  change Sail.sys_misaligned_byte_by_byte with false.
  rewrite SailCheckedRamRead.uint_bv_unsigned64, Hodd.
  change (1 =? 0) with false.
  rewrite mem_misaligned_allowed_w2_exp0.
  cbn [orb].
  apply mem_misaligned_split_access_w2_of_ctz, Hctz.
Qed.

Lemma mem_misaligned_split_misaligned_w2_odd (pa : paddr) :
  Z.rem (bv_unsigned pa) 2 = 1 ->
  Sail.split_misaligned (ST.Physaddr pa) 2 0 ST.CanSplit = ST.returnM (2, 1).
Proof.
  intro Hodd.
  apply mem_misaligned_split_misaligned_w2_of_ctz; [exact Hodd|].
  now apply mem_misaligned_ctz_odd.
Qed.

Lemma mem_misaligned_order_two :
  Sail.misaligned_order 2 = (0, 1, 1).
Proof. vm_compute. reflexivity. Qed.

(* ========================================================================= *)
(* Hart's increasing-order partition for the same odd W2 access              *)
(* ========================================================================= *)

Lemma mem_misaligned_max_width_odd_two (a : Z) :
  a mod 2 = 1 -> max_aligned_width a 2 = W1.
Proof. intros H. unfold max_aligned_width. rewrite H. cbn. reflexivity. Qed.

Lemma mem_misaligned_step_two (fuel : nat) (pa : vaddr) :
  split_chunks_aux (S (S fuel)) pa 2 =
  (pa, max_aligned_width (bv_unsigned pa) 2) ::
    split_chunks_aux (S fuel)
      (bv_add_Z pa (Z.of_nat (width_bytes (max_aligned_width (bv_unsigned pa) 2))))
      (2 - width_bytes (max_aligned_width (bv_unsigned pa) 2)).
Proof. cbn [split_chunks_aux]. reflexivity. Qed.

Lemma mem_misaligned_step_one (fuel : nat) (pa : vaddr) :
  split_chunks_aux (S fuel) pa 1 =
  (pa, W1) :: split_chunks_aux fuel (bv_add_Z pa 1) 0.
Proof. cbn [split_chunks_aux]. reflexivity. Qed.

Lemma mem_misaligned_split_zero (fuel : nat) (pa : vaddr) :
  split_chunks_aux fuel pa 0 = [].
Proof. destruct fuel; reflexivity. Qed.

Lemma mem_misaligned_rem_mod_two (pa : paddr) :
  Z.rem (bv_unsigned pa) 2 = 1 -> bv_unsigned pa mod 2 = 1.
Proof.
  intro H. rewrite Z.rem_mod_nonneg in H by (pose proof (bv_unsigned_in_range 64 pa); lia).
  exact H.
Qed.

Lemma mem_misaligned_chunks_w2_odd (pa : paddr) :
  Z.rem (bv_unsigned pa) 2 = 1 ->
  split_access_chunks pa W2 = [(pa, W1); (advance pa 1, W1)].
Proof.
  intro Hodd.
  assert (Hmod : bv_unsigned pa mod 2 = 1) by (apply mem_misaligned_rem_mod_two; exact Hodd).
  unfold split_access_chunks.
  change (split_chunks_aux 8 pa 2 = [(pa, W1); (advance pa 1, W1)]).
  rewrite mem_misaligned_step_two.
  rewrite mem_misaligned_max_width_odd_two by exact Hmod.
  cbn [width_bytes].
  rewrite mem_misaligned_step_one.
  rewrite mem_misaligned_split_zero.
  reflexivity.
Qed.

Definition mem_misaligned_w2_odd_addr : paddr := Z_to_bv 64 0x80000011.

Lemma mem_misaligned_split_w2_odd_concrete :
  Sail.split_misaligned (ST.Physaddr mem_misaligned_w2_odd_addr) 2 0 ST.CanSplit
    = ST.returnM (2, 1).
Proof.
  apply mem_misaligned_split_misaligned_w2_odd.
  vm_compute. reflexivity.
Qed.

Lemma mem_misaligned_chunks_w2_odd_concrete :
  split_access_chunks mem_misaligned_w2_odd_addr W2 =
  [(mem_misaligned_w2_odd_addr, W1);
   (Z_to_bv 64 0x80000012, W1)].
Proof.
  rewrite mem_misaligned_chunks_w2_odd.
  - cbn [mem_misaligned_w2_odd_addr advance]. vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Theorem mem_misaligned_w2_odd_split_agrees (pa : paddr) :
  Z.rem (bv_unsigned pa) 2 = 1 ->
  Sail.split_misaligned (ST.Physaddr pa) 2 0 ST.CanSplit = ST.returnM (2, 1) /\
  split_access_chunks pa W2 = [(pa, W1); (advance pa 1, W1)].
Proof.
  intro Hodd. split.
  - now apply mem_misaligned_split_misaligned_w2_odd.
  - now apply mem_misaligned_chunks_w2_odd.
Qed.

(* ========================================================================= *)
(* Successful Sail bytewise reads versus Hart's W2 chunk partition           *)
(* ========================================================================= *)

(* The actual successful two-read Sail run.  Each event is produced by the
   generated [read_ram], not assumed from a bus trace. *)
Lemma mem_misaligned_two_w1_reads_run base size ram pa s :
  range_contains base size pa W1 = true ->
  range_contains base size (advance pa 1) W1 = true ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.bind
        (Sail.read_ram ST.Read_plain (sail_plain_ram_access PlainData) (ST.Physaddr pa) 1 false)
        (fun _ =>
          Sail.read_ram ST.Read_plain (sail_plain_ram_access PlainData)
            (ST.Physaddr (advance pa 1)) 1 false))
      (s, ram)
      (sail_plain_ram_payload ram (advance pa 1) W1, tt)
      (s, ram) tr /\
    tr = [sail_plain_ram_event PlainData ram pa W1;
          sail_plain_ram_event PlainData ram (advance pa 1) W1].
Proof.
  intros H0 H1.
  pose proof (sail_read_plain_ram_exact base size PlainData pa W1 s ram H0) as Hr0.
  pose proof (sail_read_plain_ram_exact base size PlainData (advance pa 1) W1 s ram H1) as Hr1.
  eexists. split.
  - eapply sail_run_bind.
    + exact Hr0.
    + cbn beta iota zeta. exact Hr1.
  - cbn [app]. reflexivity.
Qed.

Local Lemma mem_misaligned_advance_zero (pa : paddr) : advance pa 0 = pa.
Proof. apply bv_add_Z_0. Qed.

Local Lemma mem_misaligned_advance_succ (pa : paddr) (n : nat) :
  advance pa (S n) = advance (bv_add_Z pa 1) n.
Proof.
  unfold advance. rewrite Nat2Z.inj_succ.
  replace (Z.succ (Z.of_nat n)) with (1 + Z.of_nat n)%Z by lia.
  apply bv_add_Z_add_l.
Qed.

Local Lemma mem_misaligned_enqueue_aux_append pa xs ys :
  sbuf_enqueue_bytes_aux pa (xs ++ ys) =
  sbuf_enqueue_bytes_aux pa xs ++
  sbuf_enqueue_bytes_aux (advance pa (length xs)) ys.
Proof.
  revert pa. induction xs as [|b xs IH]; intro pa.
  - cbn [length sbuf_enqueue_bytes_aux app]. now rewrite mem_misaligned_advance_zero.
  - cbn [length sbuf_enqueue_bytes_aux app]. now rewrite IH, mem_misaligned_advance_succ.
Qed.

Local Lemma mem_misaligned_addressed_bytes_two_one ram pa :
  addressed_bytes pa (mem_read_bytes ram pa 2) =
  addressed_bytes pa (mem_read_bytes ram pa 1) ++
  addressed_bytes (advance pa 1) (mem_read_bytes ram (advance pa 1) 1).
Proof.
  change (mem_read_bytes ram pa 2) with (mem_read_bytes ram pa (1 + 1)).
  rewrite mem_read_bytes_append.
  unfold addressed_bytes.
  rewrite mem_misaligned_enqueue_aux_append.
  rewrite length_mem_read_bytes.
  rewrite map_app.
  reflexivity.
Qed.

Local Lemma mem_misaligned_data_read_bytes_one ram pa :
  flat_map data_read_bytes [ram_read_txn ram RData (pa, W1)] =
  addressed_bytes pa (mem_read_bytes ram pa 1).
Proof.
  change (flat_map data_read_bytes (map (ram_read_txn ram RData) [(pa, W1)]) =
    addressed_bytes pa (mem_read_bytes ram pa 1)).
  apply partition_read_bytes.
  apply (PartitionMore pa W1 0 [] (PartitionDone (advance pa 1))).
Qed.

Lemma mem_misaligned_sail_two_w1_bytes base size ram pa :
  range_contains base size pa W1 = true ->
  range_contains base size (advance pa 1) W1 = true ->
  flat_map data_read_bytes
    (ram_reads base size
      [sail_plain_ram_event PlainData ram pa W1;
       sail_plain_ram_event PlainData ram (advance pa 1) W1])
  = addressed_bytes pa (mem_read_bytes ram pa 2).
Proof.
  intros H0 H1.
  unfold ram_reads.
  cbn [flat_map].
  rewrite sail_plain_ram_event_projects by exact H0.
  rewrite sail_plain_ram_event_projects by exact H1.
  change (flat_map data_read_bytes
    ([ram_read_txn ram RData (pa, W1)] ++
     [ram_read_txn ram RData (advance pa 1, W1)]) =
    addressed_bytes pa (mem_read_bytes ram pa 2)).
  rewrite flat_map_app.
  rewrite mem_misaligned_data_read_bytes_one.
  rewrite mem_misaligned_data_read_bytes_one.
  rewrite mem_misaligned_addressed_bytes_two_one.
  reflexivity.
Qed.

Theorem mem_misaligned_w2_odd_reads_match_hart base size ram pa s :
  Z.rem (bv_unsigned pa) 2 = 1 ->
  range_contains base size pa W1 = true ->
  range_contains base size (advance pa 1) W1 = true ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.bind
        (Sail.read_ram ST.Read_plain (sail_plain_ram_access PlainData) (ST.Physaddr pa) 1 false)
        (fun _ =>
          Sail.read_ram ST.Read_plain (sail_plain_ram_access PlainData)
            (ST.Physaddr (advance pa 1)) 1 false))
      (s, ram)
      (sail_plain_ram_payload ram (advance pa 1) W1, tt)
      (s, ram) tr /\
    ram_reads base size tr =
      map (ram_read_txn ram RData) (split_access_chunks pa W2) /\
    flat_map data_read_bytes (ram_reads base size tr) =
      addressed_bytes pa (mem_read_bytes ram pa 2).
Proof.
  intros Hodd H0 H1.
  destruct (mem_misaligned_two_w1_reads_run base size ram pa s H0 H1) as (tr & Hrun & Htr).
  exists tr. repeat split; [exact Hrun| |].
  - rewrite Htr. rewrite mem_misaligned_chunks_w2_odd by exact Hodd.
    unfold ram_reads. cbn [flat_map map].
    rewrite SailPlainRamRead.sail_plain_ram_event_projects by exact H0.
    rewrite SailPlainRamRead.sail_plain_ram_event_projects by exact H1.
    reflexivity.
  - rewrite Htr.
    apply mem_misaligned_sail_two_w1_bytes; assumption.
Qed.

Theorem mem_misaligned_w2_odd_addr_reads_match_hart base size ram s :
  range_contains base size mem_misaligned_w2_odd_addr W1 = true ->
  range_contains base size (Z_to_bv 64 0x80000012) W1 = true ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.bind
        (Sail.read_ram ST.Read_plain (sail_plain_ram_access PlainData)
          (ST.Physaddr mem_misaligned_w2_odd_addr) 1 false)
        (fun _ =>
          Sail.read_ram ST.Read_plain (sail_plain_ram_access PlainData)
            (ST.Physaddr (Z_to_bv 64 0x80000012)) 1 false))
      (s, ram)
      (sail_plain_ram_payload ram (Z_to_bv 64 0x80000012) W1, tt)
      (s, ram) tr /\
    flat_map data_read_bytes (ram_reads base size tr) =
      addressed_bytes mem_misaligned_w2_odd_addr
        (mem_read_bytes ram mem_misaligned_w2_odd_addr 2).
Proof.
  intros H0 H1.
  assert (Hadv : advance mem_misaligned_w2_odd_addr 1 = Z_to_bv 64 0x80000012)
    by (unfold advance, mem_misaligned_w2_odd_addr; vm_compute; reflexivity).
  assert (Hodd : Z.rem (bv_unsigned mem_misaligned_w2_odd_addr) 2 = 1)
    by (unfold mem_misaligned_w2_odd_addr; vm_compute; reflexivity).
  assert (H1' : range_contains base size (advance mem_misaligned_w2_odd_addr 1) W1 = true)
    by (rewrite Hadv; exact H1).
  destruct (mem_misaligned_w2_odd_reads_match_hart base size ram
    mem_misaligned_w2_odd_addr s Hodd H0 H1')
    as (tr & Hrun & _ & Hbytes).
  exists tr. split.
  - rewrite <- Hadv. exact Hrun.
  - exact Hbytes.
Qed.

Corollary mem_misaligned_w2_odd_addr_split_and_reads :
  Sail.split_misaligned (ST.Physaddr mem_misaligned_w2_odd_addr) 2 0 ST.CanSplit
    = ST.returnM (2, 1) /\
  split_access_chunks mem_misaligned_w2_odd_addr W2 =
    [(mem_misaligned_w2_odd_addr, W1); (Z_to_bv 64 0x80000012, W1)] /\
  forall base size ram (s : ST.regstate),
    range_contains base size mem_misaligned_w2_odd_addr W1 = true ->
    range_contains base size (Z_to_bv 64 0x80000012) W1 = true ->
    exists tr,
      flat_map data_read_bytes (ram_reads base size tr) =
        addressed_bytes mem_misaligned_w2_odd_addr
          (mem_read_bytes ram mem_misaligned_w2_odd_addr 2).
Proof.
  split.
  - apply mem_misaligned_split_w2_odd_concrete.
  - split.
    + apply mem_misaligned_chunks_w2_odd_concrete.
    + intros base size ram s H0 H1.
      destruct (mem_misaligned_w2_odd_addr_reads_match_hart base size ram s H0 H1)
        as (tr & _ & Hbytes).
      exists tr. exact Hbytes.
Qed.
