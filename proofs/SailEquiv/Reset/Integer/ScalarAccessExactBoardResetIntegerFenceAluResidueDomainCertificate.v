(** Provider-independent encoding-to-domain induction for the residue-aware
    cold-reset instruction certificate.  Four-byte instructions may start at
    either halfword residue, while upper immediates remain word-aligned. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart PMP.
From RocqVMProofs.SailEquiv Require Import
  BareFetch DecodeEquiv_Upper RvcAddiComposition RvcEquiv_AluMacro
  DecodedBaseALU RvcBaseHalfwordFamilies.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareRvcRamSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetRvcFetchDomain.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetRvcProgramFromLength.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardMixedIntegerRamSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardReset32BitFetchDomain.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerFenceAluResidueLinear.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardLinearRamSchedule.

Import ListNotations.
Open Scope Z_scope.

Fixpoint reset_integer_fence_alu_residue_byte_length
    (steps : list reset_integer_fence_alu_residue_step) : Z :=
  match steps with
  | [] => 0
  | ResidueRvc _ _ _ :: rest => 2 + reset_integer_fence_alu_residue_byte_length rest
  | _ :: rest => 4 + reset_integer_fence_alu_residue_byte_length rest
  end.

(** No PMP or range facts are stored here.  The global byte bound supplies
    them through `scalar_exact_board_reset_32bit_fetch_domain`. *)
Fixpoint reset_integer_fence_alu_residue_encoding_certificate
    (ram : RamState) (pc : paddr)
    (steps : list reset_integer_fence_alu_residue_step) : Prop :=
  match steps with
  | [] => True
  | ResidueRvc insn body rd :: rest =>
      rvc_alu_encoding (ram_half ram pc) insn body rd /\
      reset_integer_fence_alu_residue_encoding_certificate ram (bv_add_Z pc 2) rest
  | ResidueUpper kind uimm rd :: rest =>
      Z.rem (bv_unsigned pc) 4 = 0 /\
      ram_word32 ram pc = encode_upper (mixed_upper_opcode kind) uimm rd /\
      reset_integer_fence_alu_residue_encoding_certificate ram (bv_add_Z pc 4) rest
  | ResidueBaseAlu op rd :: rest =>
      ram_word32 ram pc = encode_base_alu op rd /\
      reset_integer_fence_alu_residue_encoding_certificate ram (bv_add_Z pc 4) rest
  | ResidueFenceI raw :: rest =>
      ram_word32 ram pc = raw /\ decode32 raw = Some I_FenceI /\
      reset_integer_fence_alu_residue_encoding_certificate ram (bv_add_Z pc 4) rest
  end.

Local Definition residue_reset_pmp := csr_pmp (hart_csr scalar_board_reset_hart).
Local Definition residue_reset_head := reset_integer_fence_alu_residue_head.

Theorem scalar_exact_board_reset_integer_fence_alu_residue_certificate_from_global_bound
    (ram : RamState) (steps : list reset_integer_fence_alu_residue_step)
    (pc : paddr) :
  reset_integer_fence_alu_residue_encoding_certificate ram pc steps ->
  0x80000000 <= bv_unsigned pc ->
  bv_unsigned pc + reset_integer_fence_alu_residue_byte_length steps <= 0x100000000 ->
  (Z.rem (bv_unsigned pc) 4 = 0 \/ Z.rem (bv_unsigned pc) 4 = 2) ->
  @linear_ram_certificate reset_integer_fence_alu_residue_step
    reset_integer_fence_alu_residue_advance residue_reset_head
    ram residue_reset_pmp pc steps.
Proof.
  assert (Hlength : forall code, 0 <= reset_integer_fence_alu_residue_byte_length code).
  { intro code. induction code as [|x xs IH]; cbn [reset_integer_fence_alu_residue_byte_length].
    - lia.
    - destruct x; cbn [reset_integer_fence_alu_residue_byte_length]; lia. }
  assert (Hbuild : forall code here,
      reset_integer_fence_alu_residue_encoding_certificate ram here code ->
      0x80000000 <= bv_unsigned here ->
      bv_unsigned here + reset_integer_fence_alu_residue_byte_length code <= 0x100000000 ->
      (Z.rem (bv_unsigned here) 4 = 0 \/ Z.rem (bv_unsigned here) 4 = 2) ->
      @linear_ram_certificate reset_integer_fence_alu_residue_step
        reset_integer_fence_alu_residue_advance residue_reset_head
        ram residue_reset_pmp here code).
  { induction code as [|step rest IH]; intros here Henc Hbase Hbound Hres.
    - exact I.
    - pose proof (Hlength rest) as Hrestlen.
      destruct step as [insn body rd|kind uimm rd|op rd|raw].
      + cbn [reset_integer_fence_alu_residue_encoding_certificate
          reset_integer_fence_alu_residue_byte_length] in Henc, Hbound.
        destruct Henc as (Hinsn & Htail).
        assert (Hinside : 0x80000000 <= bv_unsigned here < 0x100000000) by lia.
        pose proof (scalar_exact_board_reset_rvc_fetch_domain here Hinside) as Hdomain.
        cbn [linear_ram_certificate residue_reset_head reset_integer_fence_alu_residue_head].
        split; [|].
        -- split; [exact Hinsn|]. unfold scalar_bare_rvc_ram_fetch_ok.
           destruct Hres as [Hrem|Hrem].
           ++ left. destruct Hdomain as [Ha _]. exact (conj Hrem (Ha Hrem)).
           ++ right. destruct Hdomain as [_ Ht]. exact (conj Hrem (Ht Hrem)).
        -- assert (Hlt : bv_unsigned here + 2 < bv_modulus 64) by (unfold bv_modulus; lia).
           pose proof (scalar_reset_rvc_next_unsigned here Hlt) as Hnext.
           pose proof (scalar_reset_rvc_next_residue here Hlt) as Hflip.
           assert (Hbase' : 0x80000000 <= bv_unsigned (bv_add_Z here 2)) by (rewrite Hnext; lia).
           assert (Hbound' : bv_unsigned (bv_add_Z here 2) +
               reset_integer_fence_alu_residue_byte_length rest <= 0x100000000)
             by (rewrite Hnext; lia).
           apply (IH (bv_add_Z here 2) Htail Hbase' Hbound').
           destruct Hres as [H0|H2]; [right; exact (proj1 Hflip H0)|left; exact (proj2 Hflip H2)].
      + cbn [reset_integer_fence_alu_residue_encoding_certificate
          reset_integer_fence_alu_residue_byte_length] in Henc, Hbound.
        destruct Henc as (Hrem & Hword & Htail).
        assert (Hfour : bv_unsigned here + 4 <= 0x100000000) by lia.
        pose proof (scalar_exact_board_reset_32bit_fetch_domain here Hbase Hfour) as Hdomain.
        destruct Hdomain as (Hrange & _ & _ & HP4 & _ & _).
        cbn [linear_ram_certificate residue_reset_head reset_integer_fence_alu_residue_head].
        split; [exact (conj Hrem (conj Hword (conj Hrange HP4)))|].
        assert (Hlt : bv_unsigned here + 4 < bv_modulus 64) by (unfold bv_modulus; lia).
        pose proof (scalar_reset32_add4_unsigned here Hlt) as Hnext.
        pose proof (scalar_reset32_add4_preserves_residue here Hlt) as Hpreserve.
        assert (Hbase' : 0x80000000 <= bv_unsigned (bv_add_Z here 4)) by (rewrite Hnext; lia).
        assert (Hbound' : bv_unsigned (bv_add_Z here 4) +
            reset_integer_fence_alu_residue_byte_length rest <= 0x100000000)
          by (rewrite Hnext; lia).
        apply (IH (bv_add_Z here 4) Htail Hbase' Hbound').
        destruct Hres as [H0|H2]; [left; now rewrite Hpreserve|right; now rewrite Hpreserve].
      + cbn [reset_integer_fence_alu_residue_encoding_certificate
          reset_integer_fence_alu_residue_byte_length] in Henc, Hbound.
        destruct Henc as (Hword & Htail).
        assert (Hfour : bv_unsigned here + 4 <= 0x100000000) by lia.
        pose proof (scalar_exact_board_reset_32bit_fetch_domain here Hbase Hfour) as Hdomain.
        destruct Hdomain as (Hrange4 & Hrange2lo & Hrange2hi & HP4 & HP2lo & HP2hi).
        assert (Hshape :
          (Z.rem (bv_unsigned here) 4 = 0 /\
           range_contains 0x80000000 0x80000000 here W4 = true /\
           pmp_check residue_reset_pmp PrivM here W4 AccFetch = true) \/
          (Z.rem (bv_unsigned here) 4 = 2 /\
           range_contains 0x80000000 0x80000000 here W2 = true /\
           range_contains 0x80000000 0x80000000 (bv_add_Z here 2) W2 = true /\
           pmp_check residue_reset_pmp PrivM here W2 AccFetch = true /\
           pmp_check residue_reset_pmp PrivM (bv_add_Z here 2) W2 AccFetch = true)).
        { destruct Hres as [H0|H2].
          - left. exact (conj H0 (conj Hrange4 HP4)).
          - right. exact (conj H2 (conj Hrange2lo (conj Hrange2hi (conj HP2lo HP2hi)))). }
        cbn [linear_ram_certificate residue_reset_head reset_integer_fence_alu_residue_head].
        split; [exact (conj Hword Hshape)|].
        assert (Hlt : bv_unsigned here + 4 < bv_modulus 64) by (unfold bv_modulus; lia).
        pose proof (scalar_reset32_add4_unsigned here Hlt) as Hnext.
        pose proof (scalar_reset32_add4_preserves_residue here Hlt) as Hpreserve.
        assert (Hbase' : 0x80000000 <= bv_unsigned (bv_add_Z here 4)) by (rewrite Hnext; lia).
        assert (Hbound' : bv_unsigned (bv_add_Z here 4) +
            reset_integer_fence_alu_residue_byte_length rest <= 0x100000000)
          by (rewrite Hnext; lia).
        apply (IH (bv_add_Z here 4) Htail Hbase' Hbound').
        destruct Hres as [H0|H2]; [left; now rewrite Hpreserve|right; now rewrite Hpreserve].
      + cbn [reset_integer_fence_alu_residue_encoding_certificate
          reset_integer_fence_alu_residue_byte_length] in Henc, Hbound.
        destruct Henc as (Hword & Hdecode & Htail).
        assert (Hfour : bv_unsigned here + 4 <= 0x100000000) by lia.
        pose proof (scalar_exact_board_reset_32bit_fetch_domain here Hbase Hfour) as Hdomain.
        destruct Hdomain as (HW4 & HW2lo & HW2hi & HP4 & HP2lo & HP2hi).
        assert (Hshape :
          (Z.rem (bv_unsigned here) 4 = 0 /\
           range_contains 0x80000000 0x80000000 here W4 = true /\
           pmp_check residue_reset_pmp PrivM here W4 AccFetch = true) \/
          (Z.rem (bv_unsigned here) 4 = 2 /\
           range_contains 0x80000000 0x80000000 here W2 = true /\
           range_contains 0x80000000 0x80000000 (bv_add_Z here 2) W2 = true /\
           pmp_check residue_reset_pmp PrivM here W2 AccFetch = true /\
           pmp_check residue_reset_pmp PrivM (bv_add_Z here 2) W2 AccFetch = true)).
        { destruct Hres as [H0|H2].
          - left. exact (conj H0 (conj HW4 HP4)).
          - right. exact (conj H2 (conj HW2lo (conj HW2hi (conj HP2lo HP2hi)))). }
        cbn [linear_ram_certificate residue_reset_head reset_integer_fence_alu_residue_head].
        split; [exact (conj Hdecode (conj Hword Hshape))|].
        assert (Hlt : bv_unsigned here + 4 < bv_modulus 64) by (unfold bv_modulus; lia).
        pose proof (scalar_reset32_add4_unsigned here Hlt) as Hnext.
        pose proof (scalar_reset32_add4_preserves_residue here Hlt) as Hpreserve.
        assert (Hbase' : 0x80000000 <= bv_unsigned (bv_add_Z here 4)) by (rewrite Hnext; lia).
        assert (Hbound' : bv_unsigned (bv_add_Z here 4) +
            reset_integer_fence_alu_residue_byte_length rest <= 0x100000000)
          by (rewrite Hnext; lia).
        apply (IH (bv_add_Z here 4) Htail Hbase' Hbound').
        destruct Hres as [H0|H2]; [left; now rewrite Hpreserve|right; now rewrite Hpreserve].
  }
  intros Henc Hbase Hbound Hres.
  eapply Hbuild; eauto.
Qed.

