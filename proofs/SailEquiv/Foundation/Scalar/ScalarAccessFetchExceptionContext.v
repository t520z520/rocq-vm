(** * Canonical S-stage exception payloads for instruction fetch *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  ScalarAccessOrdinaryTrapHandler Sv39EquivWalkBody.

Open Scope Z_scope.

Lemma sail_s_stage_address_context va gpa access fault context :
  Sail.build_exception_context (ST.Virtaddr va) gpa access fault ST.S_Stage = ST.returnM context ->
  exists exception, context = Sail.make_exception_context exception va false None.
Proof.
  unfold Sail.build_exception_context.
  destruct (Sail.translationException access fault) as [exception | T action next].
  - assert (Haddr : Sail.zero_extend' 64 va = va).
    { change (bv_zero_extend 64 va = va). apply bv_zero_extend_idemp. }
    intro Hcontext.
    exists exception. unfold Sail.make_exception_context.
    cbn [ST.Defs.bind ST.Interface.iMon_bind] in Hcontext.
    inversion Hcontext; subst context. now rewrite Haddr.
  - discriminate.
Qed.

Lemma scalar_sv39_fetch_context_kind fault context va :
  (exists exception, context = Sail.make_exception_context exception va false None) ->
  Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
    Z_to_bv 6 (exception_code (sv39_walk_exception AccFetch fault)) ->
  exists exception,
    scalar_address_exception (sv39_walk_exception AccFetch fault) exception /\
    context = scalar_address_exception_context exception va.
Proof.
  intros (exception & ->) Hcode.
  change (Sail.exceptionType_bits_forwards exception =
    Z_to_bv 6 (exception_code (sv39_walk_exception AccFetch fault))) in Hcode.
  exists exception. split; [|reflexivity].
  destruct exception.
  all: repeat match goal with
    | u : unit |- _ => destruct u
    | u : ST.breakpoint_cause |- _ => destruct u
    | u : ST.ext_exc_type |- _ => destruct u
    end.
  all: destruct fault; try solve [constructor].
  all: apply (f_equal (@bv_unsigned 6%N)) in Hcode; vm_compute in Hcode; discriminate Hcode.
Qed.
