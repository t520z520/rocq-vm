(** * Generated CSR decoding for symbolic addresses and register fields *)
From Stdlib Require Import ZArith.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge CsrComposition CsrEquiv_DecodeMscratch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessCsrDecodeRawPrefix ScalarAccessCsrDecodeRawPrefix96 ScalarAccessCsrDecodeRawPrefix352
  ScalarAccessCsrDecodeCandidate ScalarAccessCsrDecodeSelectedBody.

Local Lemma scalar_csr_decoder_accept {A} (test : bool) (candidate : ST.M (option A))
    (rest : ST.M A) (value : A) :
  test = true -> candidate = ST.returnM (Some value) ->
  ST.Defs.bind (if test then candidate else ST.returnM None)
    (fun decoded => match decoded with Some v => ST.returnM v | None => rest end) = ST.returnM value.
Proof. intros -> ->. reflexivity. Qed.

Local Ltac csr_select_option Hguard Hcandidate :=
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?body else ST.returnM None)
           (fun w => match w with Some v => ST.returnM v | None => ?rest end) = ST.returnM ?value =>
      exact (scalar_csr_decoder_accept test body rest value Hguard Hcandidate)
  end.

Local Ltac csr_discard_option Hguard :=
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?body else ST.returnM None)
           (fun w => match w with Some v => ST.returnM v | None => ?rest end) = _ =>
      refine (eq_trans (ScalarAccessCsrDecodeRawPrefix.csr_reject_option test body rest Hguard) _)
  end.

Definition scalar_csr_raw_decoder_to_candidates (raw : word32) (Hword : scalar_csr_raw_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_csr_raw_decoder_prefix_352 raw Hword;
    destruct Hword as (Hopcode & Hfunct_zero & Hfunct_four);
    repeat (scalar_csr_decoder_peel_all raw Hopcode Hfunct_zero Hfunct_four);
    reflexivity).
Defined.

Theorem scalar_sail_decode_csr_symbolic csr src rd imm op :
  Sail.ext_decode (encode_csr_raw csr src rd imm op) =
  ST.returnM (CsrEquiv_DecodeMscratch.sail_csr_decoded csr src rd imm op).
Proof.
  set (raw := encode_csr_raw csr src rd imm op).
  assert (Hword : scalar_csr_raw_fields raw) by apply scalar_csr_encoding_fields.
  scalar_csr_decoder_resume scalar_csr_raw_decoder_to_candidates raw Hword.
  pose proof (ScalarAccessCsrDecodeCandidate.scalar_csr_register_guard csr src rd imm op) as Hregister.
  pose proof (ScalarAccessCsrDecodeCandidate.scalar_csr_immediate_guard csr src rd imm op) as Himmediate.
  destruct imm; cbn [CsrEquiv_DecodeMscratch.sail_csr_decoded].
  - csr_discard_option Hregister.
    csr_select_option Himmediate (scalar_generated_csr_immediate_candidate_correct csr src rd true op).
  - csr_select_option Hregister (scalar_generated_csr_register_candidate_correct csr src rd false op).
Qed.
