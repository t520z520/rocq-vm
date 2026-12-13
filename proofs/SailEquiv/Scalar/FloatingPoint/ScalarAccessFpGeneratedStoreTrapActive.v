(** * Lift a generated FP store trap body into the active-step trace *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge
  PCBridge ScalarAccessActiveLoad ActiveOpImm.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_fp_generated_store_trap_has_active_run {B}
    (handle : effect_handler_on (ST.regstate * B))
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (read_reg : forall r kind s b,
      handle _ (SI.RegRead r kind) (s, b) = Some (ST.register_lookup r s, (s, b)))
    (write_reg : forall r kind value s b,
      handle _ (SI.RegWrite r kind value) (s, b) = Some (tt, (ST.register_set r value s, b)))
    s mem fetched raw instruction reentrant step_no translated (trap : ST.ExecutionResult)
    t_irq t_reenter t_fetch t_decode t_exec :
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  sail_run handle (Sail.ext_decode raw) (fetched, mem) instruction (fetched, mem) t_decode ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  (match trap with ST.ExecuteAs _ => False | _ => True end) ->
  sail_run handle (Sail.execute instruction)
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), mem)
    trap (translated, mem) t_exec ->
  exists t_active,
    sail_run handle (Sail.run_hart_active step_no) (s, mem)
      (ST.Step_Execute (trap,
        active_base_instruction_info s raw instruction reentrant))
      (translated, mem) t_active.
Proof.
  intros Hirq Hreenter Hfetch Hdecode Hlanding Hnot_execute Hexec.
  eapply sail_run_hart_active_scalar_base with (handle := handle)
    (s := s) (b := mem) (fetched := fetched) (bfetched := mem)
    (decoded := fetched) (bdecoded := mem) (s_body := translated) (b_body := mem)
    (step_no := step_no) (word := raw) (instruction := instruction)
    (reentrant := reentrant) (outcome := trap)
    (t_irq := t_irq) (t_reenter := t_reenter) (t_fetch := t_fetch)
    (t_decode := t_decode) (t_exec := t_exec).
  - exact no_extra.
  - exact read_reg.
  - exact write_reg.
  - exact Hirq.
  - exact Hreenter.
  - exact Hfetch.
  - exact Hdecode.
  - exact Hlanding.
  - exact Hnot_execute.
  - exact Hexec.
Qed.
