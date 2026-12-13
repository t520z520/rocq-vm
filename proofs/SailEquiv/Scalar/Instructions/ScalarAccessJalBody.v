(** * Generated JAL decode, target, and link on the scalar Sail board *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge XRegBridge
  HartStateEquiv SailPhysicalBus SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  ScalarAccessLoadState PrivEquiv_MretSretMacro ExecEquiv_Branch DecodeEquiv_Jump
  JumpComposition JumpAlignment HalfwordJumpComposition.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_jal_body h s (imm : bv 21) (rd : reg_id) (len : Z) :=
  sail_xwrite (put_sail_nextpc s (jump_target h imm)) rd (bv_add_Z (hart_pc h) len).

(** The generated next-PC latch holds the link at entry. JAL commits the
    target to that latch and writes the old link to rd, preserving the
    remaining architectural relationship. *)
Theorem sail_scalar_jal_body board mem h s (imm20 : bv 20) (rd : reg_id) len :
  let raw := encode_jal imm20 rd in
  let imm := bv_concat 21 imm20 (Z_to_bv 1 0) in
  let dst := jump_target h imm in
  let body := scalar_jal_body h s imm rd len in
  let handle := sail_scalar_physical_effects board in
  R_hart h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  (aligned_jump dst \/
    @access_vec_dec 64 dst 0 = Z_to_bv 1 0 /\ sail_misa_c_enabled s) ->
  decode32 raw = Some (I_JAL rd (sext64 imm)) /\
  Sail.ext_decode raw = ST.returnM (ST.JAL (imm, ST.Regidx rd)) /\
  (exists trace, sail_run handle (Sail.execute (ST.JAL (imm, ST.Regidx rd)))
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg h rd (bv_add_Z (hart_pc h) len)) body /\
  sail_nextpc body = dst.
Proof.
  intros raw imm dst body handle Hstate Hnext Hjump.
  destruct (jump_decode_agrees_jal imm20 rd) as [Hdecode Hdecode_sail].
  split; [exact Hdecode |]. split; [exact Hdecode_sail |].
  assert (Hexec : exists trace,
    sail_run (with_registers reject_effects) (Sail.execute_JAL imm (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS body trace).
  { unfold body, scalar_jal_body. rewrite <- Hnext.
    destruct Hjump as [Hword | [Hhalf Hc]].
    - exact (JumpComposition.execute_jal_exact reject_effects h s imm rd len
        (R_hart_pc _ _ Hstate) (R_hart_xregs _ _ Hstate) Hnext Hword).
    - exact (execute_jal_halfword_exact reject_effects h s imm rd len
        ltac:(intros; reflexivity) (R_hart_pc _ _ Hstate) (R_hart_xregs _ _ Hstate)
        Hnext Hhalf Hc). }
  split.
  - destruct Hexec as [trace Hrun]. exists trace.
    apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
    exact Hrun.
  - unfold body, scalar_jal_body. split.
    + now apply R_hart_write_xreg, R_hart_put_sail_nextpc.
    + rewrite xwrite_preserves_sail_nextpc. apply sail_nextpc_put_nextpc.
Qed.
