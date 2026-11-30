From Stdlib Require Import ZArith List Bool.
From stdpp Require Import base numbers bitvector.definitions gmap.
From RocqVM.Base Require Import Types BitOps.

Import ListNotations.
Open Scope Z_scope.

(** * Fast Executable Memory Abstraction (Strictly for [src/Exec/])

    In Rocq, [fast_mem] is a pure [gmap Z byte] with zero axioms.
    During OCaml extraction ([src/Exec/Extract.v]), [fast_mem] is mapped to
    [Fast_mem.t] (an OCaml [Bytes.t] + [Int64.t] flat buffer), giving O(1)
    RAM/ROM/Disk access and millisecond image loading without modifying a
    single line of the formal semantics in [src/ISA/], [src/Bus/], or
    [src/Machine/]. *)

Definition fast_mem : Type := gmap Z byte.

Definition fmem_create (_base _size : Z) : fast_mem := ∅.

Definition fmem_read_byte (m : fast_mem) (addr : Z) : byte :=
  default (Z_to_bv 8 0) (m !! addr).

Definition fmem_write_byte (m : fast_mem) (addr : Z) (b : byte) : fast_mem :=
  <[addr := b]> m.

Fixpoint fmem_read_bytes (m : fast_mem) (addr : Z) (n : nat) : list byte :=
  match n with
  | O => []
  | S n' => fmem_read_byte m addr :: fmem_read_bytes m (addr + 1) n'
  end.

Fixpoint fmem_write_bytes (m : fast_mem) (addr : Z) (bs : list byte) : fast_mem :=
  match bs with
  | [] => m
  | b :: rest => fmem_write_bytes (fmem_write_byte m addr b) (addr + 1) rest
  end.
