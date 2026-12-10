From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessCsrDecodeRawPrefix ScalarAccessBoardFenceIGeneratedPrefix
  ScalarAccessBoardFenceIGeneratedPrefix416.

Local Ltac scalar_fencei_skip_svinval_guard raw opcode funct :=
  lazymatch goal with
  | |- ST.Defs.bind
      (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Svinval)
        (ST.returnM ?test)) ?branch = _ =>
      refine (eq_trans
        (ScalarAccessBoardFenceIGeneratedPrefix.scalar_fencei_skip_svinval
          test branch ltac:(scalar_fencei_reject_guard raw opcode funct)) _);
      cbn beta iota zeta
  end.

Definition scalar_fencei_decoder_prefix_432 (raw : word32)
    (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fencei_decoder_prefix_416 raw fields;
    destruct fields as [opcode funct];
    repeat first [scalar_fencei_skip_svinval_guard raw opcode funct
                 | scalar_fencei_decoder_peel raw opcode funct];
    reflexivity).
Defined.
