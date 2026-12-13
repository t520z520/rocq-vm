From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamWriteAdapter RamReadAdapter
  FetchWitness BareFetch PCBridge SailFetchControl.

Import ListNotations.
Open Scope Z_scope.

(* The physical instruction-fetch read at the executable RAM base used by the
   checked Sail witnesses.  This file relates only the actual Sail fetch-read
   fragment [fetch_bytes] to the strict [registers_and_ram_reads] handler.  It
   does not claim that the control prefix of [Sail.fetch] (Ziccif alignment,
   extension gates, and the RVC decision) is already proved. *)

(* The request emitted by [Sail.read_ram] for a 4-byte bare fetch at [entry],
   kept in the exact form used by the generated code. *)
Definition sf_req : SI.MemReq.t :=
  SI.MemReq.make
    (ST.AK_Read (ST.Read_plain, ST.InstructionFetch tt))
    (TypeCasts.cast_N
       (Operators_mwords.add_vec_int
          (Sail.bits_of_physaddr
             (ST.Physaddr (Sail.zero_extend' 64
                (Sail.bits_of_virtaddr (ST.Virtaddr entry)))))
          (0 * 4))
       (N2Z.id ST.Arch.addr_size))
    tt (Z.to_N 4) (Z.to_N 0).

(* The 32-bit value assembled by the actual Sail read path from the four RAM
   bytes starting at [entry].  The outer update is the single split access
   performed by [checked_mem_read]; [from_bytes_le] is Sail's RAM assembly. *)
Definition sf_sail_word (ram : RamState) (pa : paddr) : ST.bits (4 * 8) :=
  Operators_mwords.update_subrange_vec_dec
    (Sail.zeros' (8 * 1 * 4)) (8 * (0 + 1) * 4 - 1) (8 * 0 * 4)
    (Sail.from_bytes_le 4
      (@ST.Defs.bytes_of_bv 4
        (Z_to_bv (8 * SI.MemReq.size sf_req)
          (little_endian_to_bv 8
            (mem_read_bytes ram pa (width_bytes W4)))))).

Lemma sf_req_address : ram_address sf_req = entry.
Proof. reflexivity. Qed.

Lemma sf_req_size : SI.MemReq.size sf_req = 4%N.
Proof. reflexivity. Qed.

(* Actual Sail [fetch_bytes] path for the aligned executable-RAM fixture.
   RAM is arbitrary: only the four bytes at the fetch address are observed.
   The run is framed by [registers_and_ram_reads], emits exactly one 4-byte
   instruction-fetch read at [entry], and returns the Sail-assembled word. *)
Theorem sail_fetch_bytes_framed (ram : RamState) :
  exists tr,
    sail_run (registers_and_ram_reads 0x80000000 0x1000)
      (Sail.fetch_bytes entry entry 4)
      (fetch_state, ram)
      (ST.FetchBytes_Success (width := 4) (sf_sail_word ram entry))
      (fetch_state, ram) tr /\
    fetch_reads tr = [(bv_unsigned entry, 4%N)].
Proof.
  eexists. split.
  - eapply run_sail_sound with (fuel := 2048%nat).
    reflexivity.
  - reflexivity.
Qed.

(* The same run is validated against the relational RAM slave.  This is the
   bridge back to [FetchWitness]/[BareFetch]: the Sail request and response are
   a legal read-only RAM trace and leave RAM unchanged. *)
Theorem sail_fetch_bytes_physical (ram : RamState) :
  exists tr,
    sail_run (registers_and_ram_reads 0x80000000 0x1000)
      (Sail.fetch_bytes entry entry 4)
      (fetch_state, ram)
      (ST.FetchBytes_Success (width := 4) (sf_sail_word ram entry))
      (fetch_state, ram) tr /\
    fetch_reads tr = [(bv_unsigned entry, 4%N)] /\
    bus_txns_step (ram_bus_step 0x80000000 0x1000)
      (ram_reads 0x80000000 0x1000 tr) ram ram.
Proof.
  destruct (sail_fetch_bytes_framed ram) as (tr & Hrun & Hreads).
  exists tr. split; [exact Hrun | split; [exact Hreads |]].
  exact (proj1 (registers_and_ram_reads_sound _ _ _ _ _ _ _ _ Hrun)).
Qed.

(* The assembled word is not vacuous: the fixture RAM contains the 16-bit
   C.NOP encoding 0x0001, and Sail assembles the 32-bit word 0x00000001. *)
Example sf_sail_word_c_nop :
  sf_sail_word vm_ram entry = Z_to_bv 32 1.
Proof. vm_compute. reflexivity. Qed.

(* On the same C.NOP image, the Sail-assembled word is exactly the handwritten
   two-halfword [ram_word32]. *)
Example sf_sail_word_c_nop_agrees :
  sf_sail_word vm_ram entry = ram_word32 vm_ram entry.
Proof. vm_compute. reflexivity. Qed.

(* The read fragment is exactly the four bytes [mem_read_bytes ram entry 4];
   this is the payload consumed by [sf_sail_word].  It is a definitional
   unfolding, kept as a named fact for downstream byte-order lemmas. *)
Lemma sf_sail_word_unfold ram :
  sf_sail_word ram entry =
  Operators_mwords.update_subrange_vec_dec
    (Sail.zeros' (8 * 1 * 4)) (8 * (0 + 1) * 4 - 1) (8 * 0 * 4)
    (Sail.from_bytes_le 4
      (@ST.Defs.bytes_of_bv 4
        (Z_to_bv (8 * SI.MemReq.size sf_req)
          (little_endian_to_bv 8
            (mem_read_bytes ram (ram_address sf_req) (width_bytes W4)))))).
Proof.
  rewrite sf_req_address. reflexivity.
Qed.

(* The shared BareFetch lemma identifies the handwritten word with the
   canonical little-endian payload.  The only remaining byte-order fact for
   [sf_sail_word] is Sail's own [from_bytes_le]/[bytes_of_bv] assembly; this
   helper consumes it without duplicating the concrete macro witness. *)
Lemma sf_sail_word_ram_word32_of_payload ram pa
    (H : sf_sail_word ram pa =
      Z_to_bv 32 (little_endian_to_bv 8 (mem_read_bytes ram pa 4))) :
  sf_sail_word ram pa = ram_word32 ram pa.
Proof.
  rewrite H. symmetry. apply ram_word32_wide_payload.
Qed.

(* Small concrete guard facts from the generated control path. *)
Lemma sf_entry_bit0 :
  neq_vec (@access_vec_dec 64 (@to_sail_word 64 entry) 0)
    (MachineWord.MachineWord.N_to_word 1 (0 + 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma sf_entry_bit1 :
  neq_vec (@access_vec_dec 64 (@to_sail_word 64 entry) 1)
    (MachineWord.MachineWord.N_to_word 1 (0 + 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma sf_entry_aligned :
  Sail.is_aligned_vaddr (ST.Virtaddr (@to_sail_word 64 entry)) 4 = true.
Proof. vm_compute. reflexivity. Qed.

(* The fixture PC is the Sail word for the executable base. *)
Lemma sf_sail_pc_fixture : sail_pc fetch_state = @to_sail_word 64 entry.
Proof. vm_compute. reflexivity. Qed.

(* Actual [Sail.fetch] F_Base control at the fixture, via the checked
   [SailFetchControl.sail_fetch_aligned_base_from_bytes] wrapper around the
   real Ziccif path.  The remaining fetch-control premise is the exact Sail
   [isRVC] result for the assembled word. *)
Theorem sail_fetch_base_from_physical (ram : RamState)
    (Hbase : Sail.isRVC
      (@subrange_vec_dec 32 (sf_sail_word ram entry) 15 0) = ST.returnM false) :
  exists tr,
    sail_run (registers_and_ram_reads 0x80000000 0x1000)
      (Sail.fetch tt) (fetch_state, ram)
      (ST.F_Base (sf_sail_word ram entry)) (fetch_state, ram) tr.
Proof.
  destruct (sail_fetch_bytes_framed ram) as (trb & Hread & _).
  apply (sail_fetch_aligned_base_from_bytes 0x80000000 0x1000
    fetch_state fetch_state ram (sf_sail_word ram entry) trb).
  - rewrite sf_sail_pc_fixture. apply sf_entry_bit0.
  - rewrite sf_sail_pc_fixture. apply sf_entry_bit1.
  - rewrite sf_sail_pc_fixture. apply sf_entry_aligned.
  - exact Hbase.
  - exact Hread.
Qed.
