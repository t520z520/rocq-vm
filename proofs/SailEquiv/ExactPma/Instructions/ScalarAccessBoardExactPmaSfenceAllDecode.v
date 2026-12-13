(** * Certify the fixed SFENCE.VMA x0,x0 word from MISA.S *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import MachineWord Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun IrqEquivTimerProfile
  ScalarAccessSfenceAllDecode ScalarAccessBoardSfenceAll ScalarAccessBoardSfenceSelected
  ScalarAccessBoardExactPmaSfenceSelectedReplay.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_exact_board_sfence_all_decoded_from_misa s :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) (MachineWord.N_to_word 1 1) = true ->
  scalar_exact_board_sfence_decoded s (Z_to_bv 32 0x12000073) (Z_to_bv 5 0) (Z_to_bv 5 0).
Proof.
  intro HS. split; [exact scalar_sfence_all_decode_source|].
  assert (Hguard : exists trace,
    sail_run (with_registers reject_effects) (Sail.virtual_memory_supported tt) s true s trace /\
    Forall scalar_sfence_decoder_read trace).
  { eexists. split.
    - unfold Sail.virtual_memory_supported, Sail.currentlyEnabled. cbn.
      eapply SailRunNext with (v := ST.register_lookup sail_r_misa s) (s1 := s).
      + reflexivity.
      + cbn beta.
        assert (Heq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
          (MachineWord.N_to_word 1 (1 + 0)) = true) by exact HS.
        rewrite Heq. cbn. constructor.
    - constructor; [reflexivity|constructor]. }
  destruct Hguard as (trace & Hread & Hreads).
  exists s, (((trace ++ []) ++ []) ++ []). split; [reflexivity|]. split.
  - change (sail_run (with_registers reject_effects)
      (Sail.ext_decode ScalarAccessSfenceAllDecode.sfence_all_word) s
      ScalarAccessSfenceAllDecode.sfence_all_sail s (((trace ++ []) ++ []) ++ [])).
    rewrite ScalarAccessSfenceAllDecode.scalar_sfence_all_decode_shape.
    eapply sail_run_bind with (v := Some ScalarAccessSfenceAllDecode.sfence_all_sail) (s1 := s); [|constructor].
    eapply sail_run_bind with (v := true) (s1 := s); [|constructor].
    unfold ST.Defs.or_boolM. eapply sail_run_bind; [exact Hread|constructor].
  - now rewrite !app_nil_r.
Qed.
