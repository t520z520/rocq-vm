From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  RamReadAdapter RamWriteAdapter RamChunks SailByteAssembly.

Import ListNotations.
Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Open Scope Z_scope.

(** * Q7a: the Sv39 PTE-load read effect

    This is the first, deliberately small step of Q7.  It isolates the actual
    generated Sail RAM read used for a page-table entry:

      [read_ram Read_plain (Load PageTableEntry) pa 8 false]

    The handler below recognises exactly that request, reuses the existing
    plain/register handler for everything else, and returns the little-endian
    64-bit payload from RAM.  The result is one [BusLoad pa W8 RPTW] bus
    transaction, and RAM is unchanged.

    This file does not claim the full checked [read_pte] run (PMA/PMP/split/
    MMIO gates) and it does not perform any A/D update.  Those are later Q7
    steps. *)

(** The request emitted by [Sail.read_ram] for a 64-bit PTE read. *)
Definition pte_read_request (pa : paddr) : SI.MemReq.t :=
  SI.MemReq.make (ST.AK_Read (ST.Read_plain, ST.Load ST.PageTableEntry))
    pa tt (Z.to_N 8) 0%N.

(** Recognize only an untagged, in-range, read-plain PTE request of width 8. *)
Definition pte_ram_read_access base size (mr : SI.MemReq.t) :
    option (paddr * AccessWidth * ReadKind) :=
  match SI.MemReq.access_kind mr, bus_width (SI.MemReq.size mr) with
  | ST.AK_Read (ST.Read_plain, ST.Load ST.PageTableEntry), Some W8 =>
      let pa := ram_address mr in
      if (N.eqb (SI.MemReq.num_tag mr) 0 &&
          range_contains base size pa W8)%bool
      then Some (pa, W8, RPTW)
      else None
  | _, _ => None
  end.

(** A handler that accepts one PTE read and delegates all other effects to the
    existing plain/register handler. *)
Definition with_pte_ram_reads base size
    (fallback : effect_handler_on (ST.regstate * RamState)) :
    effect_handler_on (ST.regstate * RamState) :=
  fun T oc =>
    match oc in SI.outcome _ A return _ -> option (A * (ST.regstate * RamState)) with
    | SI.MemRead mr => fun '(s, ram) =>
         match pte_ram_read_access base size mr with
         | Some (pa, w, _) =>
             Some (inl (Z_to_bv _ (little_endian_to_bv 8
                        (mem_read_bytes ram pa (width_bytes w))),
                        Z_to_bv _ 0), (s, ram))
         | None => fallback _ (SI.MemRead mr) (s, ram)
         end
    | eff => fallback _ eff
    end.

Definition registers_and_pte_reads base size :
    effect_handler_on (ST.regstate * RamState) :=
  with_pte_ram_reads base size (registers_and_ram_reads base size).

Definition pte_read_payload (ram : RamState) (pa : paddr) : word64 :=
  Z_to_bv 64 (little_endian_to_bv 8 (mem_read_bytes ram pa 8)).

Definition pte_read_event (ram : RamState) (pa : paddr) :
    SI.iEvent (fun _ => ST.exception) :=
  SI.IEvent (SI.MemRead (pte_read_request pa))
    (inl (pte_read_payload ram pa, Z_to_bv 0 0)).

Definition pte_read_txn (ram : RamState) (pa : paddr) : BusTxn :=
  (BusLoad pa W8 RPTW, BusOk (pte_read_payload ram pa)).

(** Project an accepted PTE-read event to its bus transaction. *)
Definition pte_ram_read_txns base size
    (ev : SI.iEvent (fun _ => ST.exception)) : list BusTxn :=
  match ev with
  | SI.IEvent (SI.MemRead mr) (inl (data, _)) =>
      match pte_ram_read_access base size mr with
      | Some (pa, w, k) =>
          [(BusLoad pa w k, BusOk (Z_to_bv 64 (bv_unsigned data)))]
      | None => []
      end
  | _ => []
  end.

Lemma pte_read_payload_range (ram : RamState) (pa : paddr) :
  (0 <= little_endian_to_bv 8 (mem_read_bytes ram pa 8) < bv_modulus 64)%Z.
Proof.
  pose proof (little_endian_to_bv_bound 8 (mem_read_bytes ram pa 8)) as H.
  change (@length (bv 8) (mem_read_bytes ram pa 8)) with
    (@length byte (mem_read_bytes ram pa 8)) in H.
  rewrite length_mem_read_bytes in H.
  cbn [bv_modulus] in H.
  cbn [bv_modulus].
  exact H.
Qed.

Lemma pte_read_payload_eq_le (ram : RamState) (pa : paddr) :
  pte_read_payload ram pa = le_bytes_to_word64 (mem_read_bytes ram pa 8).
Proof. reflexivity. Qed.

Lemma pte_read_payload_bytes (ram : RamState) (pa : paddr) :
  word_to_le_bytes W8 (pte_read_payload ram pa) = mem_read_bytes ram pa 8.
Proof.
  unfold pte_read_payload.
  change (word_to_le_bytes W8
    (le_bytes_to_word64 (mem_read_bytes ram pa 8)) = mem_read_bytes ram pa 8).
  apply bytes_word_roundtrip.
  cbn [width_bytes].
  apply length_mem_read_bytes.
Qed.

Lemma pte_read_request_access base size (pa : paddr) :
  range_contains base size pa W8 = true ->
  pte_ram_read_access base size (pte_read_request pa) = Some (pa, W8, RPTW).
Proof.
  intro Hrange.
  unfold pte_ram_read_access, pte_read_request.
  cbn [SI.MemReq.access_kind SI.MemReq.size SI.MemReq.num_tag
       width_bytes_Z width_bytes bus_width].
  change (ram_address _) with (Z_to_bv 64 (bv_unsigned pa)).
  rewrite Z_to_bv_bv_unsigned.
  rewrite Hrange.
  cbn.
  reflexivity.
Qed.

Theorem sail_read_pte_ram_exact base size (pa : paddr)
    (s : ST.regstate) (ram : RamState) :
  range_contains base size pa W8 = true ->
  sail_run (registers_and_pte_reads base size)
    (Sail.read_ram ST.Read_plain (ST.Load ST.PageTableEntry)
      (ST.Physaddr pa) 8 false)
    (s, ram) (pte_read_payload ram pa, tt) (s, ram)
    [pte_read_event ram pa].
Proof.
  intro Hrange.
  pose proof (pte_read_request_access base size pa Hrange) as Haccess.
  unfold Sail.read_ram, pte_read_event, Sail.__id.
  econstructor.
  - cbn [registers_and_pte_reads with_pte_ram_reads
         with_plain_ram_reads with_registers_and_bus reject_effects].
    rewrite Haccess. reflexivity.
  - cbn beta iota zeta.
    unfold pte_read_payload.
    rewrite sail_from_bytes_le8_roundtrip.
    constructor.
Qed.

Theorem pte_read_event_projects base size (ram : RamState) (pa : paddr) :
  range_contains base size pa W8 = true ->
  pte_ram_read_txns base size (pte_read_event ram pa) = [pte_read_txn ram pa].
Proof.
  intro Hrange.
  unfold pte_read_event, pte_ram_read_txns, pte_read_txn.
  rewrite pte_read_request_access by exact Hrange.
  unfold pte_read_payload at 1.
  rewrite Z_to_bv_small.
  - reflexivity.
  - apply pte_read_payload_range.
Qed.

Theorem pte_read_bus_step base size (ram : RamState) (pa : paddr) :
  range_contains base size pa W8 = true ->
  bus_txns_step (ram_bus_step base size) [pte_read_txn ram pa] ram ram.
Proof.
  intro Hrange.
  unfold pte_read_txn, pte_read_payload, le_bytes_to_word64.
  change (bus_txns_step (ram_bus_step base size)
    [(BusLoad pa W8 RPTW,
      BusOk (le_bytes_to_word64 (mem_read_bytes ram pa (width_bytes W8))))]
    ram ram).
  econstructor.
   - constructor. exact Hrange.
   - constructor.
Qed.
