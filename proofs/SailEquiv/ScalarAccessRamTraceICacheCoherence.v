(** * RAM schedules preserve instruction cache bytes outside their writes *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions gmap.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary ScalarAccessBoardCoherentHalfFetch.

Open Scope Z_scope.

(** The ordinary unsigned interval form for a RAM bank below the physical
    bitvector limit. Loads and faulting transactions leave RAM unchanged,
    and successful stores and AMOs use the same interval frame. *)
Theorem scalar_ram_bus_txns_preserve_icache_from_disjoint_intervals base size txns ram final ic :
  base + size < bv_modulus 64 ->
  bus_txns_step (ram_bus_step base size) txns ram final ->
  icache_byte_matches_ram ram ic ->
  Forall (fun txn : BusTxn =>
    forall addr width,
      bus_req_write_range (fst txn) = Some (addr, width) ->
      forall pa b, ic !! pa = Some b ->
        bv_unsigned pa < bv_unsigned addr \/ bv_unsigned addr + width <= bv_unsigned pa) txns ->
  icache_byte_matches_ram final ic.
Proof.
  intros Hbank Hrun.
  induction Hrun as [current|req resp rest current next final Hstep Hrest IH];
    intros Hcoherent Havoid.
  - exact Hcoherent.
  - inversion Havoid as [|txn tail Hhead Htail]; subst.
    apply IH; [|exact Htail].
    inversion Hstep; subst; try exact Hcoherent.
    all: subst bs || subst new_bs.
    all: apply scalar_icache_coherent_disjoint_write; [| |exact Hcoherent].
    all: rewrite length_word_to_le_bytes.
    all: try solve [intros pa b Hentry; eapply Hhead; [reflexivity|exact Hentry]].
    all: match goal with
    | Hrange : range_contains ?lo ?n ?addr ?w = true |- _ =>
        unfold range_contains in Hrange; apply bool_decide_eq_true_1 in Hrange as [_ Htop];
        change (bv_unsigned addr + Z.of_nat (width_bytes w) <= lo + n) in Htop; lia
    end.
Qed.
