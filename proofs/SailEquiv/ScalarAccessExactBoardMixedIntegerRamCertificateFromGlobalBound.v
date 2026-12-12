(** Cold-reset certificate bridge for mixed compressed and upper-immediate
    programs.  Source encoding plus a byte-length bound yields the per-step
    exact-board RAM/PMP fetch certificate. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.Machine Require Import Virt.
From RocqVM.ISA Require Import Hart CSR PMP.
From RocqVMProofs.SailEquiv Require Import
  BareFetch DecodeEquiv_Upper RvcAddiComposition RvcEquiv_AluMacro
  ScalarAccessExactBoardBareRvcRamSchedule ScalarAccessBoardInitialBare
  ScalarAccessExactBoardResetRvcFetchDomain
  ScalarAccessExactBoardResetRvcProgramFromLength
  ScalarAccessExactBoardMixedIntegerRamSchedule.

Open Scope Z_scope.

Fixpoint mixed_integer_byte_length (steps : list mixed_integer_step) : Z :=
  match steps with
  | [] => 0
  | MixedRvcStep _ _ _ :: rest => 2 + mixed_integer_byte_length rest
  | MixedUpperStep _ _ _ :: rest => 4 + mixed_integer_byte_length rest
  end.

(** The encoding-only certificate records alignment exactly where a four-byte
    instruction needs it.  RVC steps can start at either halfword residue. *)
Fixpoint mixed_integer_source_encoding_certificate (ram : RamState)
    (pc : paddr) (steps : list mixed_integer_step) : Prop :=
  match steps with
  | [] => True
  | MixedRvcStep insn body rd :: rest =>
      rvc_alu_encoding (ram_half ram pc) insn body rd /\
      mixed_integer_source_encoding_certificate ram (bv_add_Z pc 2) rest
  | MixedUpperStep kind uimm rd :: rest =>
      Z.rem (bv_unsigned pc) 4 = 0 /\
      ram_word32 ram pc = encode_upper (mixed_upper_opcode kind) uimm rd /\
      mixed_integer_source_encoding_certificate ram (bv_add_Z pc 4) rest
  end.

Lemma mixed_reset_add4_unsigned (pc : paddr) :
  bv_unsigned pc + 4 < bv_modulus 64 ->
  bv_unsigned (bv_add_Z pc 4) = bv_unsigned pc + 4.
Proof.
  intro Hlt. rewrite bv_add_Z_unsigned. unfold bv_wrap.
  rewrite Z.mod_small; [reflexivity|].
  pose proof (bv_unsigned_in_range _ pc). lia.
Qed.

Lemma mixed_reset_add4_aligned_residue (pc : paddr) :
  bv_unsigned pc + 4 < bv_modulus 64 ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  Z.rem (bv_unsigned (bv_add_Z pc 4)) 4 = 0.
Proof.
  intros Hlt Hrem.
  rewrite mixed_reset_add4_unsigned by exact Hlt.
  assert (Hmod : bv_unsigned pc mod 4 = 0).
  { rewrite <- Z.rem_mod_nonneg; [exact Hrem|apply bv_unsigned_in_range|lia]. }
  pose proof (bv_unsigned_in_range _ pc) as Hunsigned.
  rewrite Z.rem_mod_nonneg by lia.
  rewrite <- (Z.add_mod_idemp_l (bv_unsigned pc) 4 4 ltac:(lia)), Hmod.
  reflexivity.
Qed.

Theorem scalar_exact_board_mixed_integer_ram_certificate_from_global_bound
    (ram : RamState) (steps : list mixed_integer_step) :
  let pc0 : paddr := Z_to_bv 64 0x80000000 in
  mixed_integer_source_encoding_certificate ram pc0 steps ->
  bv_unsigned pc0 + mixed_integer_byte_length steps <= 0x100000000 ->
  mixed_integer_ram_certificate ram
    (csr_pmp (hart_csr scalar_board_reset_hart)) pc0 steps.
Proof.
  intros pc0 Hencoded Hglobal.
  assert (Hbase0 : 0x80000000 <= bv_unsigned pc0) by (unfold pc0; reflexivity).
  assert (Hrem0 : Z.rem (bv_unsigned pc0) 4 = 0) by (unfold pc0; reflexivity).
  assert (Hlength : forall code, 0 <= mixed_integer_byte_length code).
  { intro code. induction code as [|step rest IH].
    - simpl. lia.
    - destruct step; simpl; lia. }
  assert (Hbuild : forall code pc,
      mixed_integer_source_encoding_certificate ram pc code ->
      0x80000000 <= bv_unsigned pc ->
      bv_unsigned pc + mixed_integer_byte_length code <= 0x100000000 ->
      (Z.rem (bv_unsigned pc) 4 = 0 \/ Z.rem (bv_unsigned pc) 4 = 2) ->
      mixed_integer_ram_certificate ram
        (csr_pmp (hart_csr scalar_board_reset_hart)) pc code).
  { induction code as [|step rest IH]; intros pc Henc Hbase Hbound Hres.
    - exact I.
    - pose proof (Hlength rest) as Hrest.
      destruct step as [insn body rd|kind uimm rd].
      + cbn [mixed_integer_source_encoding_certificate] in Henc.
        cbn [mixed_integer_byte_length] in Hbound.
        destruct Henc as (Hinsn & Htail).
        assert (Hinside : 0x80000000 <= bv_unsigned pc < 0x100000000) by lia.
        pose proof (scalar_exact_board_reset_rvc_fetch_domain pc Hinside) as Hdomain.
        cbn [mixed_integer_ram_certificate].
        split; [exact Hinsn|]. split.
        * destruct Hres as [Hrem|Hrem].
          -- left. destruct Hdomain as (Haligned & _).
             exact (conj Hrem (Haligned Hrem)).
          -- right. destruct Hdomain as (_ & Htwo).
             exact (conj Hrem (Htwo Hrem)).
        * assert (Hnextlt : bv_unsigned pc + 2 < bv_modulus 64) by (unfold bv_modulus; lia).
          pose proof (scalar_reset_rvc_next_unsigned pc Hnextlt) as Hnext.
          assert (Hbase' : 0x80000000 <= bv_unsigned (bv_add_Z pc 2)).
          { rewrite Hnext. lia. }
          assert (Hbound' : bv_unsigned (bv_add_Z pc 2) +
              mixed_integer_byte_length rest <= 0x100000000).
          { rewrite Hnext. lia. }
          pose proof (scalar_reset_rvc_next_residue pc Hnextlt) as Hresidue.
          apply (IH (bv_add_Z pc 2) Htail Hbase' Hbound').
          destruct Hres as [Hrem|Hrem].
          -- right. now apply (proj1 Hresidue).
          -- left. now apply (proj2 Hresidue).
      + cbn [mixed_integer_source_encoding_certificate] in Henc.
        cbn [mixed_integer_byte_length] in Hbound.
        destruct Henc as (Hrem & Hword & Htail).
        assert (Hinside : 0x80000000 <= bv_unsigned pc < 0x100000000) by lia.
        assert (Hrange : range_contains 0x80000000 0x80000000 pc W4 = true).
        { now apply scalar_reset_rvc_aligned_pc_in_ram. }
        assert (Hpmp : pmp_check (csr_pmp (hart_csr scalar_board_reset_hart))
            PrivM pc W4 AccFetch = true).
        { apply scalar_reset_machine_pmp_fetch_any_width. }
        cbn [mixed_integer_ram_certificate].
        split; [exact Hrem|]. split; [exact Hword|]. split.
        * exact Hrange.
        * split; [exact Hpmp|].
          assert (Hnextlt : bv_unsigned pc + 4 < bv_modulus 64) by (unfold bv_modulus; lia).
          pose proof (mixed_reset_add4_unsigned pc Hnextlt) as Hnext.
          assert (Hbase' : 0x80000000 <= bv_unsigned (bv_add_Z pc 4)).
          { rewrite Hnext. lia. }
          assert (Hbound' : bv_unsigned (bv_add_Z pc 4) +
              mixed_integer_byte_length rest <= 0x100000000).
          { rewrite Hnext. lia. }
          assert (Hrem' : Z.rem (bv_unsigned (bv_add_Z pc 4)) 4 = 0).
          { exact (mixed_reset_add4_aligned_residue pc Hnextlt Hrem). }
          apply (IH (bv_add_Z pc 4) Htail Hbase' Hbound').
          now left.
  }
  apply (Hbuild steps pc0 Hencoded Hbase0 Hglobal).
  now left.
Qed.
