(** * Recover the actual failing translation or physical read *)
From Stdlib Require Import List Program.Equality.
From SailStdpp Require Import Values.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ScalarAccessReadRunInversion.

Import ListNotations.

Theorem scalar_translate_and_read_fault_subruns {S} (handle : effect_handler_on S)
    va width ai state final trace outcome :
  let access := ST.Load ST.Data in
  let eff := ST.AccessInfo_eff_privilege ai in
  sail_run handle (Sail.translate_and_read_value va width access ai false false false)
    state (Values.Err outcome) final trace ->
  (exists context translated t_translate t_trap,
    sail_run handle (Sail.translateAddr va access eff)
      state (Values.Err (context, tt)) translated t_translate /\
    sail_run handle (Sail.trap context) translated outcome final t_trap /\
    trace = t_translate ++ t_trap) \/
  (exists pa pbmt translated t_translate fault_pa exception read_state t_read
      fault_va addressed t_addr t_trap,
    sail_run handle (Sail.translateAddr va access eff)
      state (Values.Ok (pa, pbmt, tt)) translated t_translate /\
    sail_run handle (Sail.mem_read access pbmt eff pa width false false false)
      translated (Values.Err (fault_pa, exception)) read_state t_read /\
    sail_run handle (Sail.exception_vaddr ai va pa fault_pa)
      read_state fault_va addressed t_addr /\
    sail_run handle (Sail.memory_exception exception fault_va ai)
      addressed outcome final t_trap /\
    trace = t_translate ++ t_read ++ t_addr ++ t_trap).
Proof.
  intros access eff.
  unfold Sail.translate_and_read_value. intro Hrun.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (translated & result & walk & read_trace & Htranslate & Hread & Hsequence).
  destruct result as [[[physical pbmt] []]|[context []]]; cbn beta iota zeta in Hread.
  - right.
    destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hread)
      as (read_state & mem_result & mem_trace & tail & Hmem & Hdone & Hsuffix).
    destruct mem_result as [read_payload|[bad exception]].
    + dependent destruction Hdone.
    + destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hdone)
        as (addressed & fault_va & addr_trace & rest_trace & Haddr & Htrap & Hfailure).
      destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Htrap)
        as (trapped & trap_result & trap_trace & end_trace & Htrapped & Hend & Hfinish).
      subst trace read_trace tail rest_trace.
      dependent destruction Hend.
      exists physical, pbmt, translated, walk, bad, exception, read_state, mem_trace,
        fault_va, addressed, addr_trace, trap_trace.
      split; [exact Htranslate|]. split; [exact Hmem|]. split; [exact Haddr|].
      split; [exact Htrapped|].
      exact (f_equal (app walk) (f_equal (app mem_trace)
        (f_equal (app addr_trace) (app_nil_r trap_trace)))).
  - left.
    destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hread)
      as (trapped & trap_result & trap_trace & end_trace & Htrapped & Hend & Hfinish).
    subst trace read_trace. dependent destruction Hend.
    exists context, translated, walk, trap_trace.
    split; [exact Htranslate|]. split; [exact Htrapped|].
    exact (f_equal (app walk) (app_nil_r trap_trace)).
Qed.
