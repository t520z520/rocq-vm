(** * RV64 compressed jump and branch fields and generated redirects *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge.

Open Scope Z_scope.

Definition rvc_jump_delta (raw : word16) : bv 12 :=
  bv_concat 12 (bv_extract 12 1 raw)
    (bv_concat 11 (bv_extract 8 1 raw)
      (bv_concat 10 (bv_extract 9 2 raw)
        (bv_concat 8 (bv_extract 6 1 raw)
          (bv_concat 7 (bv_extract 7 1 raw)
            (bv_concat 6 (bv_extract 2 1 raw)
              (bv_concat 5 (bv_extract 11 1 raw)
                (bv_concat 4 (bv_extract 3 3 raw) (Z_to_bv 1 0)))))))).

Definition rvc_branch_delta (raw : word16) : bv 9 :=
  bv_concat 9 (bv_extract 12 1 raw)
    (bv_concat 8 (bv_extract 5 2 raw)
      (bv_concat 6 (bv_extract 2 1 raw)
        (bv_concat 5 (bv_extract 10 2 raw)
          (bv_concat 3 (bv_extract 3 2 raw) (Z_to_bv 1 0))))).

Lemma source_rvc_jump_decode raw :
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 5 ->
  decode16 raw = Some (I_JAL rvc_x0 (sext64 (rvc_jump_delta raw))).
Proof.
  intros Hop Hfunct. unfold decode16. cbn beta zeta. rewrite Hop, Hfunct. reflexivity.
Qed.

Lemma source_rvc_zero_branch_decode raw (neq : bool) :
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 (if neq then 7 else 6) ->
  decode16 raw = Some (I_Branch (if neq then BrNE else BrEQ)
    (rvc_reg (bv_extract 7 3 raw)) rvc_x0 (sext64 (rvc_branch_delta raw))).
Proof.
  intros Hop Hfunct. unfold decode16. cbn beta zeta.
  destruct neq; rewrite Hop, Hfunct; reflexivity.
Qed.

Lemma sail_rvc_jump_redirect (imm : bv 11) :
  Sail.execute (ST.C_J imm) =
  ST.returnM (ST.ExecuteAs (ST.JAL
    (@Sail.sign_extend' 12 21 (@concat_vec 11 1 imm ('b"0")), Sail.zreg))).
Proof. reflexivity. Qed.

Lemma sail_rvc_zero_branch_redirect (imm : bv 8) rs (neq : bool) :
  Sail.execute (if neq then ST.C_BNEZ (imm, rs) else ST.C_BEQZ (imm, rs)) =
  ST.returnM (ST.ExecuteAs (ST.BTYPE
    (@Sail.sign_extend' 9 13 (@concat_vec 8 1 imm ('b"0")), Sail.zreg,
      Sail.creg2reg_idx rs, if neq then ST.BNE else ST.BEQ))).
Proof. destruct neq; reflexivity. Qed.
