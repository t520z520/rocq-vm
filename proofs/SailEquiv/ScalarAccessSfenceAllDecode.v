(** * Generated decoding of SFENCE.VMA x0, x0 *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun IrqEquivTimerProfile.

Open Scope Z_scope.

Local Definition sfence_all_word : word32 := Z_to_bv 32 0x12000073.

Local Definition sfence_all_sail : ST.instruction :=
  ST.SFENCE_VMA (ST.Regidx (Z_to_bv 5 0), ST.Regidx (Z_to_bv 5 0)).

Local Lemma scalar_sfence_all_virtual_memory_runs fallback s :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  exists trace, sail_run (with_registers fallback) (Sail.virtual_memory_supported tt)
    s true s trace.
Proof.
  intro HS. unfold Sail.virtual_memory_supported, Sail.currentlyEnabled. cbn. eexists.
  eapply SailRunNext with (v := ST.register_lookup sail_r_misa s) (s1 := s).
  - reflexivity.
  - cbn beta.
    assert (Heq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
      (MachineWord.N_to_word 1 (1 + 0)) = true) by exact HS.
    rewrite Heq. cbn. constructor.
Qed.

Local Opaque Sail.virtual_memory_supported.

(** On the configured RV64 target, the VM availability check performs the
    supervisor-ISA register read before accepting the instruction. *)
Local Lemma scalar_sfence_all_decode_shape :
  Sail.ext_decode sfence_all_word =
    ST.Defs.bind
      (ST.Defs.bind (ST.Defs.or_boolM (Sail.virtual_memory_supported tt) (ST.returnM false))
        (fun enabled => ST.returnM (if enabled then Some sfence_all_sail else None)))
      (fun result => match result with
       | Some instruction => ST.returnM instruction
       | None => ST.returnM (ST.ILLEGAL sfence_all_word)
       end).
Proof. vm_compute. reflexivity. Qed.

Theorem sail_scalar_sfence_all_decode_runs fallback s :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  exists trace, sail_run (with_registers fallback) (Sail.ext_decode sfence_all_word)
    s sfence_all_sail s trace.
Proof.
  intro HS.
  rewrite scalar_sfence_all_decode_shape.
  destruct (scalar_sfence_all_virtual_memory_runs fallback s HS) as (tr & Hguard).
  assert (Hor : exists tr', sail_run (with_registers fallback)
      (ST.Defs.or_boolM (Sail.virtual_memory_supported tt) (ST.returnM false)) s true s tr').
  { unfold ST.Defs.or_boolM. eexists. eapply sail_run_bind; [exact Hguard|constructor]. }
  destruct Hor as (t_or & Hrun).
  eexists. eapply sail_run_bind with (v := Some sfence_all_sail) (s1 := s); [|constructor].
  eapply sail_run_bind with (v := true) (s1 := s); [exact Hrun|constructor].
Qed.
