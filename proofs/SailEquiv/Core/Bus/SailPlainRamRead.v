From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM Interface.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamWriteAdapter RamReadAdapter
  SailByteAssembly RamChunks.

Import ListNotations.
Open Scope Z_scope.

Inductive PlainRamReadPurpose := PlainFetch | PlainData.

Definition sail_plain_ram_access (p : PlainRamReadPurpose) : ST.MemoryAccessType ST.mem_payload :=
  match p with PlainFetch => ST.InstructionFetch tt | PlainData => ST.Load ST.Data end.

Definition vm_plain_ram_kind (p : PlainRamReadPurpose) : ReadKind :=
  match p with PlainFetch => RFetch | PlainData => RData end.

Definition sail_plain_ram_request p (pa : paddr) (w : AccessWidth) : SI.MemReq.t :=
  SI.MemReq.make (ST.AK_Read (ST.Read_plain, sail_plain_ram_access p))
    pa tt (Z.to_N (width_bytes_Z w)) 0%N.

Definition sail_plain_ram_payload (ram : RamState) (pa : paddr) (w : AccessWidth)
    : mword (8 * width_bytes_Z w) :=
  Z_to_bv _ (little_endian_to_bv 8 (mem_read_bytes ram pa (width_bytes w))).

Definition sail_plain_ram_event p (ram : RamState) (pa : paddr) (w : AccessWidth) : SailEvent :=
  let req := sail_plain_ram_request p pa w in
  SI.IEvent (SI.MemRead req)
    (inl (Z_to_bv _ (little_endian_to_bv 8 (mem_read_bytes ram pa (width_bytes w))),
      Z_to_bv _ 0)).

Lemma sail_plain_ram_request_access base size p pa w :
  range_contains base size pa w = true ->
  plain_ram_read_access base size (sail_plain_ram_request p pa w) =
    Some (pa, w, vm_plain_ram_kind p).
Proof.
  intro H. destruct p, w; unfold plain_ram_read_access, sail_plain_ram_request;
    cbn [sail_plain_ram_access plain_read_kind width_bytes_Z width_bytes bus_width
      SI.MemReq.access_kind SI.MemReq.size SI.MemReq.num_tag];
    change (ram_address _) with (Z_to_bv 64 (bv_unsigned pa));
    rewrite Z_to_bv_bv_unsigned.
  all: lazymatch type of H with ?g = true =>
    lazymatch goal with |- _ = ?rhs =>
      change ((if g then rhs else None) = rhs);
      now rewrite H
    end
  end.
Qed.

(* No alignment or protection assertion: this is the downstream read after
   the physical access passed those guards and selected ordinary RAM. *)
Theorem sail_read_plain_ram_exact base size p pa w s ram :
  range_contains base size pa w = true ->
  sail_run (registers_and_ram_reads base size)
    (Sail.read_ram ST.Read_plain (sail_plain_ram_access p) (ST.Physaddr pa)
      (width_bytes_Z w) false)
    (s, ram) (sail_plain_ram_payload ram pa w, tt) (s, ram)
    [sail_plain_ram_event p ram pa w].
Proof.
  intro Hrange.
  pose proof (sail_plain_ram_request_access base size p pa w Hrange) as Haccess.
  destruct w;
    unfold Sail.read_ram, sail_plain_ram_event, Sail.__id;
    econstructor.
  all: try solve [cbn [registers_and_ram_reads with_plain_ram_reads];
    rewrite Haccess; reflexivity].
  all: cbn beta iota zeta;
    unfold sail_plain_ram_payload;
    rewrite ?sail_from_bytes_le1_roundtrip, ?sail_from_bytes_le2_roundtrip,
      ?sail_from_bytes_le4_roundtrip, ?sail_from_bytes_le8_roundtrip;
    constructor.
Qed.

Lemma sail_plain_ram_event_projects base size p ram pa w :
  range_contains base size pa w = true ->
  event_ram_reads base size (sail_plain_ram_event p ram pa w) =
    [ram_read_txn ram (vm_plain_ram_kind p) (pa, w)].
Proof.
  intro Hrange. unfold sail_plain_ram_event, event_ram_reads.
  rewrite sail_plain_ram_request_access by exact Hrange.
  unfold ram_read_txn, le_bytes_to_word64.
  rewrite Z_to_bv_small.
  - reflexivity.
  - pose proof (little_endian_to_bv_bound 8 (mem_read_bytes ram pa (width_bytes w))) as H.
    change (length (mem_read_bytes ram pa (width_bytes w))) with
      (@length byte (mem_read_bytes ram pa (width_bytes w))) in H.
    rewrite length_mem_read_bytes in H. destruct w; exact H.
Qed.

Corollary sail_plain_ram_read_addressed_bytes base size p ram pa w :
  range_contains base size pa w = true ->
  flat_map (read_bytes_of_kind (vm_plain_ram_kind p))
    (ram_reads base size [sail_plain_ram_event p ram pa w]) =
  addressed_bytes pa (mem_read_bytes ram pa (width_bytes w)).
Proof.
  intro Hr. cbn [ram_reads flat_map]. rewrite sail_plain_ram_event_projects by exact Hr.
  change (flat_map (read_bytes_of_kind (vm_plain_ram_kind p))
    (map (ram_read_txn ram (vm_plain_ram_kind p)) [(pa, w)]) =
    addressed_bytes pa (mem_read_bytes ram pa (width_bytes w))).
  apply partition_read_bytes_of_kind.
  replace (width_bytes w) with (width_bytes w + 0)%nat by apply Nat.add_0_r.
  apply PartitionMore, PartitionDone.
Qed.
