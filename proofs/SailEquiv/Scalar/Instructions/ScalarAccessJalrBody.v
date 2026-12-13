(** * Generated JALR decode, target, and link on the scalar Sail board *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge XRegBridge
  HartStateEquiv SailPhysicalBus SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  ScalarAccessLoadState PrivEquiv_MretSretMacro ExecEquiv_Branch ExecEquiv_Jump
  DecodeEquiv_Jump JumpComposition JumpAlignment HalfwordJumpCompositionJalr.

Open Scope Z_scope.

Definition scalar_jalr_body h s (imm : bv 12) (rs1 rd : reg_id) (len : Z) :=
  sail_xwrite (put_sail_nextpc s (jalr_target h rs1 imm)) rd (bv_add_Z (hart_pc h) len).

(** The source and Sail compute the target from the old value of rs1,
    including when rs1 and rd coincide. The target mask clears bit zero
    before the generated jump alignment check. *)
Theorem sail_scalar_jalr_body board mem h s (imm : bv 12) (rs1 rd : reg_id) len :
  let raw := encode_jalr imm rs1 rd in
  let dst := jalr_target h rs1 imm in
  let body := scalar_jalr_body h s imm rs1 rd len in
  let handle := sail_scalar_physical_effects board in
  R_hart h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  (aligned_jump dst \/ sail_misa_c_enabled s) ->
  decode32 raw = Some (I_JALR rd rs1 (sext64 imm)) /\
  Sail.ext_decode raw = ST.returnM (ST.JALR (imm, ST.Regidx rs1, ST.Regidx rd)) /\
  (exists trace, sail_run handle (Sail.execute (ST.JALR (imm, ST.Regidx rs1, ST.Regidx rd)))
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg h rd (bv_add_Z (hart_pc h) len)) body /\
  sail_nextpc body = dst.
Proof.
  intros raw dst body handle Hstate Hnext Hjump.
  destruct (jump_decode_agrees_jalr imm rs1 rd) as [Hdecode Hdecode_sail].
  split; [exact Hdecode |]. split; [exact Hdecode_sail |].
  assert (Htarget : sail_jalr_target (read_xreg h rs1) imm = jalr_target h rs1 imm).
  { unfold jalr_target. apply jalr_target_eq. }
  assert (Hexec : exists trace,
    sail_run (with_registers reject_effects) (Sail.execute_JALR imm (ST.Regidx rs1) (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS body trace).
  { unfold body, scalar_jalr_body. rewrite <- Hnext, <- Htarget.
    destruct Hjump as [Hword | Hc].
    - apply (JumpComposition.execute_jalr_exact reject_effects h s imm rs1 rd len
        (R_hart_pc _ _ Hstate) (R_hart_xregs _ _ Hstate) Hnext).
      now rewrite Htarget.
    - exact (execute_jalr_halfword_exact reject_effects h s imm rs1 rd len
        ltac:(intros; reflexivity) (R_hart_pc _ _ Hstate) (R_hart_xregs _ _ Hstate) Hnext Hc). }
  split.
  - destruct Hexec as [trace Hrun]. exists trace.
    apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
    exact Hrun.
  - unfold body, scalar_jalr_body. split.
    + now apply R_hart_write_xreg, R_hart_put_sail_nextpc.
    + rewrite xwrite_preserves_sail_nextpc. apply sail_nextpc_put_nextpc.
Qed.
