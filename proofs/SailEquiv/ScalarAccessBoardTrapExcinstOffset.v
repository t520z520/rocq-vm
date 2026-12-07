(** * Exception handling with the instruction offset from a split access *)
From Stdlib Require Import ZArith.
From SailStdpp Require Import Values.
From RocqVMProofs.SailEquiv Require Import SailBridge
  MemComposition EcallEbreakEquiv_TrapDispatch.

Open Scope Z_scope.

Definition scalar_exception_context_set_offset
    (ctx : ST.ExceptionContext) (offset : mword 5) : ST.ExceptionContext :=
  {| ST.ExceptionContext_trap := ST.ExceptionContext_trap ctx;
     ST.ExceptionContext_excinfo_is_gva := ST.ExceptionContext_excinfo_is_gva ctx;
     ST.ExceptionContext_excinfo := ST.ExceptionContext_excinfo ctx;
     ST.ExceptionContext_excinfo2 := ST.ExceptionContext_excinfo2 ctx;
     ST.ExceptionContext_excinst := ST.ExceptionContext_excinst ctx;
     ST.ExceptionContext_excinst_offset := offset;
     ST.ExceptionContext_ext := ST.ExceptionContext_ext ctx |}.

(** The handler reads the cause, trap values, and transformed instruction
    from their own fields. The offset is available to the earlier instruction
    transformation, whose configured non-H behavior is used below. *)
Lemma sail_exception_handler_ignores_excinst_offset priv ctx pc offset :
  Sail.exception_handler priv (scalar_exception_context_set_offset ctx offset) pc =
  Sail.exception_handler priv ctx pc.
Proof.
  destruct ctx.
  unfold scalar_exception_context_set_offset, Sail.exception_handler,
    Sail.trap_handler, Sail.double_trap_cause, Sail.trap_handler_inner,
    Sail.xtval_is_gva, Sail.trapCause_bits, Sail.trapCause_is_interrupt,
    Sail.trapCause_to_str, Sail.generate_trap_event.
  reflexivity.
Qed.

Lemma sail_handle_exception_ignores_excinst_offset ctx offset :
  Sail.handle_exception (scalar_exception_context_set_offset ctx offset) =
  Sail.handle_exception ctx.
Proof.
  destruct ctx.
  unfold scalar_exception_context_set_offset, Sail.handle_exception,
    Sail.exception_handler, Sail.trap_handler, Sail.double_trap_cause,
    Sail.trap_handler_inner, Sail.xtval_is_gva, Sail.trapCause_bits,
    Sail.trapCause_is_interrupt, Sail.trapCause_to_str, Sail.generate_trap_event.
  reflexivity.
Qed.

Lemma sail_with_excinst_offset_trap_context priv pc ctx reported va :
  Sail.with_excinst_offset (ST.Trap (priv, ctx, pc)) va =
    ST.Trap (priv, reported, pc) ->
  exists offset, reported = scalar_exception_context_set_offset ctx offset.
Proof.
  destruct ctx.
  cbn [Sail.with_excinst_offset].
  intros Hreported. inversion Hreported; subst.
  eexists. reflexivity.
Qed.

Theorem sail_board_with_excinst_offset_trap_dispatch priv pc ctx reported va info :
  Sail.with_excinst_offset (ST.Trap (priv, ctx, pc)) va =
    ST.Trap (priv, reported, pc) ->
  ST.Defs.bind (Sail.transform_exception_context reported info)
    (fun c => ST.Defs.bind (Sail.exception_handler priv c pc) Sail.set_next_pc) =
  ST.Defs.bind (Sail.exception_handler priv ctx pc) Sail.set_next_pc.
Proof.
  intros Hreported.
  destruct (sail_with_excinst_offset_trap_context _ _ _ _ _ Hreported)
    as [offset ->].
  rewrite transform_exception_context_no_h, MemComposition.bind_return.
  rewrite sail_exception_handler_ignores_excinst_offset.
  reflexivity.
Qed.
