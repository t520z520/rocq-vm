(** * Recover a generated address-translation run from a successful read *)
From Stdlib Require Import List ZArith Program.Equality.
From SailStdpp Require Import Values.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_sail_run_bind_inversion {S A B} (handle : effect_handler_on S)
    (m : ST.M A) (k : A -> ST.M B) s value final trace :
  sail_run handle (ST.Defs.bind m k) s value final trace ->
  exists intermediate result prefix suffix,
    sail_run handle m s result intermediate prefix /\
    sail_run handle (k result) intermediate value final suffix /\
    trace = prefix ++ suffix.
Proof.
  revert s value final trace.
  induction m as [result | X oc cont IH]; intros s value final trace Hrun.
  - change (sail_run handle (k result) s value final trace) in Hrun.
    exists s, result, [], trace. split; [constructor|now split].
  - change (sail_run handle (SI.Next oc (fun answer => ST.Defs.bind (cont answer) k))
      s value final trace) in Hrun.
    dependent destruction Hrun.
    destruct (IH v _ _ _ _ Hrun) as (intermediate & result & prefix & suffix & Hm & Hk & Htrace).
    exists intermediate, result, (SI.IEvent oc v :: prefix), suffix.
    split; [econstructor; eassumption|]. split; [exact Hk|]. now rewrite Htrace.
Qed.

Theorem scalar_translate_and_read_success_translation {S} (handle : effect_handler_on S)
    va width ai state final trace pa payload :
  sail_run handle
    (Sail.translate_and_read_value va width (ST.Load ST.Data) ai false false false)
    state (Values.Ok (pa, payload)) final trace ->
  exists translated pbmt meta walk read_trace,
    sail_run handle
      (Sail.translateAddr va (ST.Load ST.Data) (ST.AccessInfo_eff_privilege ai))
      state (Values.Ok (pa, pbmt, meta)) translated walk /\
    sail_run handle
      (Sail.mem_read (ST.Load ST.Data) pbmt (ST.AccessInfo_eff_privilege ai) pa width
        false false false) translated (Values.Ok payload) final read_trace /\
    trace = walk ++ read_trace.
Proof.
  unfold Sail.translate_and_read_value. intro Hrun.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (translated & result & walk & read_trace & Htranslate & Hread & Htrace).
  destruct result as [[[physical pbmt] meta]|[context tag]].
  - cbn beta iota zeta in Hread.
    destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hread)
      as (read_state & mem_result & mem_trace & tail & Hmem & Hdone & Hsuffix).
    destruct mem_result as [read_payload|[bad exception]].
    + subst trace read_trace. dependent destruction Hdone.
      exists translated, pbmt, meta, walk, mem_trace.
      split; [exact Htranslate|]. split; [exact Hmem|].
      exact (f_equal (app walk) (app_nil_r mem_trace)).
    + destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hdone)
        as (addressed & fault_va & addr_trace & rest_trace & Haddr & Htrap & Hfailure_trace).
      destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Htrap)
        as (trapped & trap_result & trap_trace & end_trace & Htrapped & Hend & Htrap_trace).
      dependent destruction Hend.
  - cbn beta iota zeta in Hread.
    destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hread)
      as (trapped & trap_result & trap_trace & end_trace & Htrapped & Hend & Htrap_trace).
    dependent destruction Hend.
Qed.
