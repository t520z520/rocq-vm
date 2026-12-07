(** * Classify the generated result of failed translated reads *)
From Stdlib Require Import List Program.Equality.
From SailStdpp Require Import Values.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ScalarAccessReadRunInversion.

Local Lemma scalar_trap_run_result {S} (handle : effect_handler_on S)
    context s result final trace :
  sail_run handle (Sail.trap context) s result final trace ->
  exists privilege pc, result = ST.Trap (privilege, context, pc).
Proof.
  unfold Sail.trap. intro Hrun.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (privileged & privilege & prefix & tail & Hpriv & Hrest & _).
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrest)
    as (read_pc & pc & pc_trace & suffix & Hpc & Hdone & _).
  dependent destruction Hdone.
  now exists privilege, pc.
Qed.

Theorem scalar_translate_and_read_error_is_trap {S} (handle : effect_handler_on S)
    va width ai state final trace outcome :
  sail_run handle
    (Sail.translate_and_read_value va width (ST.Load ST.Data) ai false false false)
    state (Values.Err outcome) final trace ->
  exists privilege context pc, outcome = ST.Trap (privilege, context, pc).
Proof.
  unfold Sail.translate_and_read_value. intro Hrun.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (translated & result & walk & read_trace & Htranslate & Hread & _).
  destruct result as [[[physical pbmt] meta]|[context tag]]; cbn beta iota zeta in Hread.
  - destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hread)
      as (read_state & mem_result & mem_trace & tail & Hmem & Hdone & _).
    destruct mem_result as [read_payload|[bad exception]].
    + dependent destruction Hdone.
    + destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hdone)
        as (addressed & fault_va & addr_trace & rest_trace & Haddr & Htrap & _).
      destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Htrap)
        as (trapped & trap_result & trap_trace & end_trace & Htrapped & Hend & _).
      dependent destruction Hend.
      unfold Sail.memory_exception in Htrapped.
      destruct (scalar_trap_run_result _ _ _ _ _ _ Htrapped) as (privilege & pc & Hresult).
      exists privilege, (Sail.mem_exception_context exception fault_va ai), pc.
      exact Hresult.
  - destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hread)
      as (trapped & trap_result & trap_trace & end_trace & Htrapped & Hend & _).
    dependent destruction Hend.
    destruct (scalar_trap_run_result _ _ _ _ _ _ Htrapped) as (privilege & pc & Hresult).
    now exists privilege, context, pc.
Qed.
