(** Cold-reset global byte-bound adapter for the extended four-family linear
    certificate.  All aligned W4 geometry is shared by upper, BaseALU, and
    FENCE.I; compressed steps reuse the checked RVC fetch-domain lemmas. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart PMP.
From RocqVMProofs.SailEquiv Require Import
  BareFetch DecodeEquiv_Upper RvcAddiComposition RvcEquiv_AluMacro DecodedBaseALU RvcBaseHalfwordFamilies.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareRvcRamSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetRvcFetchDomain.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetRvcProgramFromLength.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardMixedIntegerRamSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardMixedIntegerRamCertificateFromGlobalBound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerFenceAluLinear.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardLinearRamSchedule.

Import ListNotations.
Open Scope Z_scope.

Fixpoint reset_integer_fence_alu_byte_length
    (steps : list reset_integer_fence_alu_step) : Z :=
  match steps with
  | [] => 0
  | FamilyRvc _ _ _ :: rest => 2 + reset_integer_fence_alu_byte_length rest
  | _ :: rest => 4 + reset_integer_fence_alu_byte_length rest
  end.

(** This records instruction encodings only.  The byte-bound theorem below
    supplies the RAM-window and PMP fetch checks. *)
Fixpoint reset_integer_fence_alu_encoding_certificate
    (ram : RamState) (pc : paddr)
    (steps : list reset_integer_fence_alu_step) : Prop :=
  match steps with
  | [] => True
  | FamilyRvc insn body rd :: rest =>
      rvc_alu_encoding (ram_half ram pc) insn body rd /\
      reset_integer_fence_alu_encoding_certificate ram (bv_add_Z pc 2) rest
  | FamilyUpper kind uimm rd :: rest =>
      Z.rem (bv_unsigned pc) 4 = 0 /\
      ram_word32 ram pc = encode_upper (mixed_upper_opcode kind) uimm rd /\
      reset_integer_fence_alu_encoding_certificate ram (bv_add_Z pc 4) rest
  | FamilyBaseAlu op rd :: rest =>
      Z.rem (bv_unsigned pc) 4 = 0 /\
      ram_word32 ram pc = encode_base_alu op rd /\
      reset_integer_fence_alu_encoding_certificate ram (bv_add_Z pc 4) rest
  | FamilyFenceI raw :: rest =>
      Z.rem (bv_unsigned pc) 4 = 0 /\
      ram_word32 ram pc = raw /\ decode32 raw = Some I_FenceI /\
      reset_integer_fence_alu_encoding_certificate ram (bv_add_Z pc 4) rest
  end.

Section ResetCertificate.
Variable fence_head : RamState -> PmpState -> paddr -> word32 -> Prop.

Let reset_pmp := csr_pmp (hart_csr scalar_board_reset_hart).
Let reset_head := reset_integer_fence_alu_head fence_head.

Definition reset_fence_head_from_encoding : Prop :=
  forall ram pc raw,
    raw = ram_word32 ram pc ->
    decode32 raw = Some I_FenceI ->
    Z.rem (bv_unsigned pc) 4 = 0 ->
    range_contains 0x80000000 0x80000000 pc W4 = true ->
    pmp_check reset_pmp PrivM pc W4 AccFetch = true ->
    fence_head ram reset_pmp pc raw.

Theorem scalar_exact_board_reset_integer_fence_alu_certificate_from_global_bound
    (ram : RamState) (steps : list reset_integer_fence_alu_step) (pc : paddr) :
  reset_fence_head_from_encoding ->
  reset_integer_fence_alu_encoding_certificate ram pc steps ->
  0x80000000 <= bv_unsigned pc ->
  bv_unsigned pc + reset_integer_fence_alu_byte_length steps <= 0x100000000 ->
  (Z.rem (bv_unsigned pc) 4 = 0 \/ Z.rem (bv_unsigned pc) 4 = 2) ->
  @linear_ram_certificate reset_integer_fence_alu_step
    reset_integer_fence_alu_advance reset_head
    ram reset_pmp pc steps.
Proof.
  intros Hfence Hencoded Hbase Hbound Hresidue.
  assert (Hlength : forall code,
      0 <= reset_integer_fence_alu_byte_length code).
  { intro code. induction code as [|step rest IH]; [simpl; lia|destruct step; simpl; lia]. }
  assert (Hbuild : forall code here,
      reset_integer_fence_alu_encoding_certificate ram here code ->
      0x80000000 <= bv_unsigned here ->
      bv_unsigned here + reset_integer_fence_alu_byte_length code <= 0x100000000 ->
      (Z.rem (bv_unsigned here) 4 = 0 \/
       Z.rem (bv_unsigned here) 4 = 2) ->
      @linear_ram_certificate reset_integer_fence_alu_step
        reset_integer_fence_alu_advance reset_head
        ram reset_pmp here code).
  { induction code as [|step rest IH]; intros here Henc Hlo Hbytes Hmod.
    - exact I.
    - pose proof (Hlength rest) as Hrestlen.
      destruct step as [insn body rd|kind uimm rd|op rd|raw].
      + cbn [reset_integer_fence_alu_encoding_certificate
          reset_integer_fence_alu_byte_length] in Henc, Hbytes.
        destruct Henc as [Hdecode Htail].
        assert (Hinside : 0x80000000 <= bv_unsigned here < 0x100000000)
          by lia.
        pose proof (scalar_exact_board_reset_rvc_fetch_domain here Hinside)
          as Hdomain.
        cbn [linear_ram_certificate reset_head reset_integer_fence_alu_head].
        split; [|].
        -- split; [exact Hdecode|].
           unfold scalar_bare_rvc_ram_fetch_ok.
           destruct Hmod as [Halign|Htwo].
           ++ left. destruct Hdomain as [Ha _].
              exact (conj Halign (Ha Halign)).
           ++ right. destruct Hdomain as [_ Ht].
              exact (conj Htwo (Ht Htwo)).
        -- assert (Hlt : bv_unsigned here + 2 < bv_modulus 64).
           { unfold bv_modulus. lia. }
           pose proof (scalar_reset_rvc_next_unsigned here Hlt) as Hnext.
           pose proof (scalar_reset_rvc_next_residue here Hlt) as Hres.
           assert (Hlo' : 0x80000000 <= bv_unsigned (bv_add_Z here 2)).
           { rewrite Hnext. lia. }
           assert (Hbytes' : bv_unsigned (bv_add_Z here 2) +
               reset_integer_fence_alu_byte_length rest <= 0x100000000).
           { rewrite Hnext. lia. }
           apply (IH (bv_add_Z here 2) Htail Hlo' Hbytes').
           destruct Hmod as [Ha|Ht].
           ++ right. exact (proj1 Hres Ha).
           ++ left. exact (proj2 Hres Ht).
      + cbn [reset_integer_fence_alu_encoding_certificate
          reset_integer_fence_alu_byte_length] in Henc, Hbytes.
        destruct Henc as (Halign & Hword & Htail).
        assert (Hinside : 0x80000000 <= bv_unsigned here < 0x100000000)
          by lia.
        assert (Hrange : range_contains 0x80000000 0x80000000 here W4 = true).
        { now apply scalar_reset_rvc_aligned_pc_in_ram. }
        assert (Hpmp : pmp_check reset_pmp PrivM here W4 AccFetch = true).
        { apply scalar_reset_machine_pmp_fetch_any_width. }
        cbn [linear_ram_certificate reset_head reset_integer_fence_alu_head].
        split; [exact (conj Halign (conj Hword (conj Hrange Hpmp)))|].
        assert (Hlt : bv_unsigned here + 4 < bv_modulus 64).
        { unfold bv_modulus. lia. }
        pose proof (mixed_reset_add4_unsigned here Hlt) as Hnext.
        pose proof (mixed_reset_add4_aligned_residue here Hlt Halign) as Hres.
        assert (Hlo' : 0x80000000 <= bv_unsigned (bv_add_Z here 4)).
        { rewrite Hnext. lia. }
        assert (Hbytes' : bv_unsigned (bv_add_Z here 4) +
            reset_integer_fence_alu_byte_length rest <= 0x100000000).
        { rewrite Hnext. lia. }
        apply (IH (bv_add_Z here 4) Htail Hlo' Hbytes').
        now left.
      + cbn [reset_integer_fence_alu_encoding_certificate
          reset_integer_fence_alu_byte_length] in Henc, Hbytes.
        destruct Henc as (Halign & Hword & Htail).
        assert (Hinside : 0x80000000 <= bv_unsigned here < 0x100000000)
          by lia.
        assert (Hrange : range_contains 0x80000000 0x80000000 here W4 = true).
        { now apply scalar_reset_rvc_aligned_pc_in_ram. }
        assert (Hpmp : pmp_check reset_pmp PrivM here W4 AccFetch = true).
        { apply scalar_reset_machine_pmp_fetch_any_width. }
        cbn [linear_ram_certificate reset_head reset_integer_fence_alu_head].
        split; [exact (conj Halign (conj Hword (conj Hrange Hpmp)))|].
        assert (Hlt : bv_unsigned here + 4 < bv_modulus 64).
        { unfold bv_modulus. lia. }
        pose proof (mixed_reset_add4_unsigned here Hlt) as Hnext.
        pose proof (mixed_reset_add4_aligned_residue here Hlt Halign) as Hres.
        assert (Hlo' : 0x80000000 <= bv_unsigned (bv_add_Z here 4)).
        { rewrite Hnext. lia. }
        assert (Hbytes' : bv_unsigned (bv_add_Z here 4) +
            reset_integer_fence_alu_byte_length rest <= 0x100000000).
        { rewrite Hnext. lia. }
        apply (IH (bv_add_Z here 4) Htail Hlo' Hbytes').
        now left.
      + cbn [reset_integer_fence_alu_encoding_certificate
          reset_integer_fence_alu_byte_length] in Henc, Hbytes.
        destruct Henc as (Halign & Hword & Hfence_decode & Htail).
        assert (Hinside : 0x80000000 <= bv_unsigned here < 0x100000000)
          by lia.
        assert (Hrange : range_contains 0x80000000 0x80000000 here W4 = true).
        { now apply scalar_reset_rvc_aligned_pc_in_ram. }
        assert (Hpmp : pmp_check reset_pmp PrivM here W4 AccFetch = true).
        { apply scalar_reset_machine_pmp_fetch_any_width. }
        assert (Hfence_head : fence_head ram reset_pmp here raw).
        { apply Hfence.
          - symmetry; exact Hword.
          - exact Hfence_decode.
          - exact Halign.
          - now apply scalar_reset_rvc_aligned_pc_in_ram.
          - apply scalar_reset_machine_pmp_fetch_any_width. }
        cbn [linear_ram_certificate reset_head reset_integer_fence_alu_head].
        split; [exact Hfence_head|].
        assert (Hlt : bv_unsigned here + 4 < bv_modulus 64).
        { unfold bv_modulus. lia. }
        pose proof (mixed_reset_add4_unsigned here Hlt) as Hnext.
        pose proof (mixed_reset_add4_aligned_residue here Hlt Halign) as Hres.
        assert (Hlo' : 0x80000000 <= bv_unsigned (bv_add_Z here 4)).
        { rewrite Hnext. lia. }
        assert (Hbytes' : bv_unsigned (bv_add_Z here 4) +
            reset_integer_fence_alu_byte_length rest <= 0x100000000).
        { rewrite Hnext. lia. }
        apply (IH (bv_add_Z here 4) Htail Hlo' Hbytes').
        now left.
  }
  apply (Hbuild steps pc Hencoded Hbase Hbound Hresidue).
Qed.
End ResetCertificate.
