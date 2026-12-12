(** Derive the per-fetch certificate for a recursively encoded RVC program
    from one global RAM-window bound. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart CSR PMP.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardInitialBare BareFetch RamChunks
  SailBridge RvcEquiv_AluMacro RvcAddiComposition
  ScalarAccessExactBoardBareRvcRamProgram
  ScalarAccessExactBoardBareRvcRamSchedule
  ScalarAccessExactBoardResetRvcFetchDomain.

Import ListNotations.
Open Scope Z_scope.

(** The recursive encoding premise alone; the RAM halfword address advances
    exactly as the eventual source program PC does. *)
Fixpoint scalar_bare_rvc_ram_encoded (ram : RamState) (pc : paddr)
    (code : list (ST.instruction * RvcIntegerBody * reg_id)) : Prop :=
  match code with
  | [] => True
  | (insn, body, rd) :: rest =>
      rvc_alu_encoding (ram_half ram pc) insn body rd /\
      scalar_bare_rvc_ram_encoded ram (bv_add_Z pc 2) rest
  end.

Lemma scalar_reset_rvc_next_unsigned (pc : paddr) :
  bv_unsigned pc + 2 < bv_modulus 64 ->
  bv_unsigned (bv_add_Z pc 2) = bv_unsigned pc + 2.
Proof.
  intro Hlt.
  rewrite bv_add_Z_unsigned. unfold bv_wrap.
  rewrite Z.mod_small; [reflexivity|].
  pose proof (bv_unsigned_in_range _ pc). lia.
Qed.

Lemma scalar_reset_rvc_next_residue (pc : paddr) :
  bv_unsigned pc + 2 < bv_modulus 64 ->
  (Z.rem (bv_unsigned pc) 4 = 0 ->
    Z.rem (bv_unsigned (bv_add_Z pc 2)) 4 = 2) /\
  (Z.rem (bv_unsigned pc) 4 = 2 ->
    Z.rem (bv_unsigned (bv_add_Z pc 2)) 4 = 0).
Proof.
  intro Hlt. pose proof (scalar_reset_rvc_next_unsigned pc Hlt) as Hnext.
  assert (Hnonnegative : 0 <= bv_unsigned pc) by apply bv_unsigned_in_range.
  split; intro Hrem; rewrite Hnext, Z.rem_mod_nonneg by lia.
  - assert (Hmod : bv_unsigned pc mod 4 = 0).
    { rewrite <- Z.rem_mod_nonneg; [exact Hrem|apply bv_unsigned_in_range|lia]. }
    rewrite <- (Z.add_mod_idemp_l (bv_unsigned pc) 2 4 ltac:(lia)), Hmod. reflexivity.
  - assert (Hmod : bv_unsigned pc mod 4 = 2).
    { rewrite <- Z.rem_mod_nonneg; [exact Hrem|apply bv_unsigned_in_range|lia]. }
    rewrite <- (Z.add_mod_idemp_l (bv_unsigned pc) 2 4 ltac:(lia)), Hmod. reflexivity.
Qed.

Theorem scalar_bare_rvc_ram_program_from_global_bound
    (ram : RamState) (code : list (ST.instruction * RvcIntegerBody * reg_id))
    (pc : paddr) :
  scalar_bare_rvc_ram_encoded ram pc code ->
  0x80000000 <= bv_unsigned pc ->
  bv_unsigned pc + 2 * Z.of_nat (length code) <= 0x100000000 ->
  (Z.rem (bv_unsigned pc) 4 = 0 \/ Z.rem (bv_unsigned pc) 4 = 2) ->
  scalar_bare_rvc_ram_program ram
    (csr_pmp (hart_csr scalar_board_reset_hart)) pc code.
Proof.
  revert pc.
  induction code as [|[[insn body] rd] rest IH]; intros pc Henc Hbase Hbound Hrem.
  - exact I.
  - cbn [scalar_bare_rvc_ram_encoded] in Henc.
    destruct Henc as [Hencoding Htail].
    change (bv_unsigned pc + 2 * Z.of_nat (S (length rest)) <= 0x100000000) in Hbound.
    rewrite Nat2Z.inj_succ in Hbound.
    assert (Hlen : 0 <= Z.of_nat (length rest)) by lia.
    assert (Hinside : 0x80000000 <= bv_unsigned pc < 0x100000000) by
      (split; [exact Hbase|]; pose proof (bv_unsigned_in_range _ pc); lia).
    destruct (scalar_exact_board_reset_rvc_fetch_domain pc Hinside)
      as [Haligned Htwo].
    cbn [scalar_bare_rvc_ram_program].
    split; [exact Hencoding|]. split.
    + destruct Hrem as [Hrem|Hrem].
      * specialize (Haligned Hrem) as [Hrange Hpmpfetch].
        left. exact (conj Hrem (conj Hrange Hpmpfetch)).
      * specialize (Htwo Hrem) as [Hrange Hpmpfetch].
        right. exact (conj Hrem (conj Hrange Hpmpfetch)).
    + assert (Hnextbound : bv_unsigned pc + 2 +
          2 * Z.of_nat (length rest) <= 0x100000000) by lia.
      assert (Hnextlt : bv_unsigned pc + 2 < bv_modulus 64).
      { change (bv_unsigned pc + 2 < 18446744073709551616). lia. }
      pose proof (scalar_reset_rvc_next_residue pc Hnextlt) as Hnextrem.
      assert (Hunsigned : bv_unsigned (bv_add_Z pc 2) = bv_unsigned pc + 2).
      { now apply scalar_reset_rvc_next_unsigned. }
      apply (IH (bv_add_Z pc 2) Htail).
      * rewrite Hunsigned. lia.
      * rewrite Hunsigned. exact Hnextbound.
      * destruct Hrem as [Hrem|Hrem].
        -- right. now apply (proj1 Hnextrem).
        -- left. now apply (proj2 Hnextrem).
Qed.
