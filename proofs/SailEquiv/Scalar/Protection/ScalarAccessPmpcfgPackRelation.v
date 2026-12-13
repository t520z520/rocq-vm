(** * Agreement of the generated packed PMP configuration CSR reads *)
From Stdlib Require Import Fin ZArith Lia Arith.Compare_dec.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge HartStateEquiv
  ScalarAccessPmpcfgRegisterWrite ScalarAccessPmpcfgCsrWrite ScalarAccessPmpcfgCsrRelation.

Open Scope Z_scope.

Local Lemma scalar_pmpcfg_lor_rev8 a b c d e f g h :
  Z.lor a (Z.lor b (Z.lor c (Z.lor d (Z.lor e (Z.lor f (Z.lor g h)))))) =
  Z.lor h (Z.lor g (Z.lor f (Z.lor e (Z.lor d (Z.lor c (Z.lor b a)))))).
Proof.
  apply Z.bits_inj. intro bit. repeat rewrite Z.lor_spec.
  repeat match goal with
    | |- context[Z.testbit ?x bit] => destruct (Z.testbit x bit)
  end; reflexivity.
Qed.

Local Lemma scalar_pmpcfg_pack8_as_lor (b0 b1 b2 b3 b4 b5 b6 b7 : mword 8) :
  @concat_vec 8 56 b7
    (@concat_vec 8 48 b6
      (@concat_vec 8 40 b5
        (@concat_vec 8 32 b4
          (@concat_vec 8 24 b3
            (@concat_vec 8 16 b2 (@concat_vec 8 8 b1 b0)))))) =
  Z_to_bv 64 (Z.lor (bv_unsigned b0)
    (Z.lor (Z.shiftl (bv_unsigned b1) 8)
      (Z.lor (Z.shiftl (bv_unsigned b2) 16)
        (Z.lor (Z.shiftl (bv_unsigned b3) 24)
          (Z.lor (Z.shiftl (bv_unsigned b4) 32)
            (Z.lor (Z.shiftl (bv_unsigned b5) 40)
              (Z.lor (Z.shiftl (bv_unsigned b6) 48) (Z.shiftl (bv_unsigned b7) 56)))))))).
Proof.
  rewrite <- Z_to_bv_bv_unsigned at 1.
  unfold concat_vec. rewrite !autocast_refl.
  unfold to_word_idx, MachineWord.concat. rewrite !MachineWord.cast_idx_refl.
  rewrite !bv_concat_unsigned by reflexivity.
  apply (f_equal (Z_to_bv 64)).
  apply scalar_pmpcfg_lor_rev8.
Qed.

Theorem scalar_pmpcfg_packed_agrees second cs s :
  R_pmp cs s ->
  scalar_sail_pmpcfg_packed second s =
    pack_pmpcfg_8 (csr_pmp cs) (scalar_pmpcfg_source_base second).
Proof.
  intros [Hcfg _].
  unfold scalar_sail_pmpcfg_packed, pack_pmpcfg_8.
  cbn beta zeta. rewrite scalar_pmpcfg_pack8_as_lor.
  destruct second; cbn [scalar_pmpcfg_register_base scalar_pmpcfg_source_base].
  all: repeat match goal with
    | |- context [lt_dec ?slot 16%nat] =>
      let Hslot := fresh "Hslot" in
      destruct (lt_dec slot 16%nat) as [Hslot | Hslot]; [|exfalso; apply Hslot; lia]
    end.
  all: rewrite !Hcfg; unfold scalar_pmpcfg_register_at, sail_pmpcfg_at;
    rewrite !Fin.to_nat_of_nat; reflexivity.
Qed.
