(** * Recover the actual failing phase of a generated ordinary STORE value access *)
From Stdlib Require Import List Program.Equality.
From SailStdpp Require Import Values.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  ScalarAccessReadRunInversion ScalarAccessTranslateWriteFaultInversion.

Import ListNotations.

Theorem scalar_translate_and_write_regular_fault_subruns {S}
    (handle : effect_handler_on S)
    va width (value : mword (8 * width)) ai state outcome final trace :
  sail_run handle
    (Sail.translate_and_write_value va width value (ST.Store ST.Data) ai false false false)
    state (Values.Err outcome) final trace ->
  (exists ctx translated t_translate t_trap,
    sail_run handle
      (Sail.translateAddr va (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      state (Values.Err (ctx, tt)) translated t_translate /\
    sail_run handle (Sail.trap ctx) translated outcome final t_trap /\
    trace = t_translate ++ t_trap) \/
  (exists pa pbmt translated fault_pa exception ea_state t_translate t_ea
      fault_va addressed t_addr t_trap,
    sail_run handle
      (Sail.translateAddr va (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      state (Values.Ok (pa, pbmt, tt)) translated t_translate /\
    sail_run handle
      (Sail.mem_write_ea pa width (ST.AccessInfo_eff_privilege ai)
        (ST.Store ST.Data) pbmt false false false)
      translated (Values.Err (fault_pa, exception)) ea_state t_ea /\
    sail_run handle (Sail.exception_vaddr ai va pa fault_pa)
      ea_state fault_va addressed t_addr /\
    sail_run handle (Sail.memory_exception exception fault_va ai)
      addressed outcome final t_trap /\
    trace = t_translate ++ t_ea ++ t_addr ++ t_trap) \/
  (exists pa pbmt translated addressed ea_state fault_pa exception t_translate t_ea
      t_value fault_va exception_state t_addr t_trap,
    sail_run handle
      (Sail.translateAddr va (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      state (Values.Ok (pa, pbmt, tt)) translated t_translate /\
    sail_run handle
      (Sail.mem_write_ea pa width (ST.AccessInfo_eff_privilege ai)
        (ST.Store ST.Data) pbmt false false false)
      translated (Values.Ok tt) addressed t_ea /\
    sail_run handle
      (Sail.mem_write_value pa width value (ST.AccessInfo_eff_privilege ai)
        (ST.Store ST.Data) pbmt false false false)
      addressed (Values.Err (fault_pa, exception)) ea_state t_value /\
    sail_run handle (Sail.exception_vaddr ai va pa fault_pa)
      ea_state fault_va exception_state t_addr /\
    sail_run handle (Sail.memory_exception exception fault_va ai)
      exception_state outcome final t_trap /\
    trace = t_translate ++ t_ea ++ t_value ++ t_addr ++ t_trap).
Proof.
  unfold Sail.translate_and_write_value. intro Hrun.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (translated & translation & t_translate & rest & Htranslation & Hrest & Htrace).
  destruct translation as [[[pa pbmt] []]|[ctx []]]; cbn beta iota zeta in Hrest.
  - assert (Hshort : forall m : ST.M bool,
      ST.Defs.and_boolM (ST.returnM false) m = ST.returnM false) by reflexivity.
    destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrest)
      as (condition_state & condition & t_condition & branch & Hcondition & Hbranch & Hbranch_trace).
    rewrite Hshort in Hcondition.
    assert (Hreturn : sail_run handle (ST.returnM false) translated false translated []).
    { constructor. }
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcondition Hreturn)
      as (Hcondition_value & Hcondition_state & Hcondition_trace).
    subst condition condition_state t_condition. cbn beta iota zeta in Hbranch.
    destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hbranch)
      as (ea_state & ea_result & t_ea & after_ea & Hea & Hafter_ea & Hea_trace).
    destruct ea_result as [[]|[fault_pa exception]]; cbn beta iota zeta in Hafter_ea.
    + destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hafter_ea)
        as (value_state & value_result & t_value & after_value & Hvalue & Hafter_value & Hvalue_trace).
      destruct value_result as [written|[fault_pa exception]]; cbn beta iota zeta in Hafter_value.
      * dependent destruction Hafter_value.
      * destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hafter_value)
          as (exception_state & fault_va & t_addr & after_addr & Haddr & Hafter_addr & Haddr_trace).
        destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hafter_addr)
          as (trap_state & trap_result & t_trap & tail & Htrap & Hdone & Htrap_trace).
        dependent destruction Hdone.
        right. right.
        exists pa, pbmt, translated, ea_state, value_state, fault_pa, exception,
          t_translate, t_ea, t_value, fault_va, exception_state, t_addr, t_trap.
        split; [exact Htranslation|]. split; [exact Hea|]. split; [exact Hvalue|].
        split; [exact Haddr|]. split; [exact Htrap|].
        subst trace rest branch after_ea after_value after_addr.
        cbn [app]. repeat rewrite <- app_assoc. now rewrite app_nil_r.
    + destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hafter_ea)
        as (exception_state & fault_va & t_addr & after_addr & Haddr & Hafter_addr & Haddr_trace).
      destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hafter_addr)
        as (trap_state & trap_result & t_trap & tail & Htrap & Hdone & Htrap_trace).
      dependent destruction Hdone.
      right. left.
      exists pa, pbmt, translated, fault_pa, exception, ea_state, t_translate,
        t_ea, fault_va, exception_state, t_addr, t_trap.
      split; [exact Htranslation|]. split; [exact Hea|]. split; [exact Haddr|].
      split; [exact Htrap|].
      subst trace rest branch after_ea after_addr.
      cbn [app]. repeat rewrite <- app_assoc. now rewrite app_nil_r.
  - destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrest)
      as (trap_state & trap_result & t_trap & tail & Htrap & Hdone & Htrap_trace).
    dependent destruction Hdone. left.
    exists ctx, translated, t_translate, t_trap.
    split; [exact Htranslation|]. split; [exact Htrap|].
    rewrite Htrace, Htrap_trace. now rewrite app_nil_r.
Qed.
