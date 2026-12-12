(** Concrete generated-decoder guard sanity checks for compressed FP64 loads. *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords MachineWord.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast.
From RocqVMProofs.SailEquiv Require Import SailBridge.

Open Scope Z_scope.

Definition sample_c_fldsp : word16 :=
  MachineWord.N_to_word (MachineWord.Z_idx 16) 8194%N.

Definition sample_c_fld : word16 :=
  MachineWord.N_to_word (MachineWord.Z_idx 16) 8192%N.

Example sample_c_fldsp_generated_guard :
  andb (Sail.encdec_freg_backwards_matches
      (@subrange_vec_dec 16 sample_c_fldsp 11 7))
    (andb (eq_vec (@subrange_vec_dec 16 sample_c_fldsp 15 13) (Z_to_bv 3 1))
     (eq_vec (@subrange_vec_dec 16 sample_c_fldsp 1 0) (Z_to_bv 2 2))) = true.
Proof. vm_compute. reflexivity. Qed.

Example sample_c_fld_generated_guard :
  andb (Sail.encdec_creg_backwards_matches
      (@subrange_vec_dec 16 sample_c_fld 9 7))
    (andb (Sail.encdec_cfreg_backwards_matches
      (@subrange_vec_dec 16 sample_c_fld 4 2))
     (andb (eq_vec (@subrange_vec_dec 16 sample_c_fld 15 13) (Z_to_bv 3 1))
      (eq_vec (@subrange_vec_dec 16 sample_c_fld 1 0) (Z_to_bv 2 0)))) = true.
Proof. vm_compute. reflexivity. Qed.
