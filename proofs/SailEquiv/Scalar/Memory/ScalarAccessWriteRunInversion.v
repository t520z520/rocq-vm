(** * Recover translation, address phase and value phase of an actual STORE *)
From Stdlib Require Import List Program.Equality.
From SailStdpp Require Import Values.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ScalarAccessReadRunInversion.

Import ListNotations.

Local Lemma scalar_error_result_cannot_succeed {S A B} (handle : effect_handler_on S)
    (m : ST.M B) s final trace (value : A) :
  sail_run handle (ST.Defs.bind m (fun result => ST.returnM (Values.Err result)))
    s (Values.Ok value) final trace -> False.
Proof.
  intro Hrun.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun) as
    (s1 & error & prefix & tail & Hm & Hdone & _).
  dependent destruction Hdone.
Qed.

Theorem scalar_translate_and_write_success_subruns {S} (handle : effect_handler_on S)
    va width data ai state final trace success :
  let access := ST.Store ST.Data in
  let eff := ST.AccessInfo_eff_privilege ai in
  sail_run handle (Sail.translate_and_write_value va width data access ai false false false)
    state (Values.Ok success) final trace ->
  exists pa pbmt translated addressed t_translate t_address t_value,
    sail_run handle (Sail.translateAddr va access eff)
      state (Values.Ok (pa, pbmt, tt)) translated t_translate /\
    sail_run handle (Sail.mem_write_ea pa width eff access pbmt false false false)
      translated (Values.Ok tt) addressed t_address /\
    sail_run handle (Sail.mem_write_value pa width data eff access pbmt false false false)
      addressed (Values.Ok success) final t_value /\
    trace = t_translate ++ t_address ++ t_value.
Proof.
  intros access eff.
  unfold Sail.translate_and_write_value. intro Hrun.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (translated & translated_result & t_translate & rest & Htranslation & Hrest & Htrace).
  destruct translated_result as [[[pa pbmt] []]|[context []]]; cbn beta iota zeta in Hrest.
  - assert (Hshort : forall arm : ST.M bool,
      ST.Defs.and_boolM (ST.returnM false) arm = ST.returnM false) by reflexivity.
    assert (Hreturn : forall A B (a : A) (next : A -> ST.M B),
      ST.Defs.bind (ST.returnM a) next = next a) by reflexivity.
    rewrite Hshort, Hreturn in Hrest. cbn beta iota zeta in Hrest.
    destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrest)
      as (addressed & address_result & t_address & after_address & Haddress & Htail & Haddress_trace).
    destruct address_result as [[]|[bad exception]]; cbn beta iota zeta in Htail.
    + destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Htail)
        as (written & actual_result & t_value & after_value & Hvalue & Hdone & Hvalue_trace).
      destruct actual_result as [written_ok|[bad exception]]; cbn beta iota zeta in Hdone.
      * subst trace rest after_address. dependent destruction Hdone.
        exists pa, pbmt, translated, addressed, t_translate, t_address, t_value.
        split; [exact Htranslation|]. split; [exact Haddress|]. split; [exact Hvalue|].
        exact (f_equal (app t_translate) (f_equal (app t_address) (app_nil_r t_value))).
      * destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hdone)
          as (fault_state & fault_va & fault_trace & error_trace & Haddr & Herror & _).
        exfalso. eapply scalar_error_result_cannot_succeed. exact Herror.
    + destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Htail)
        as (fault_state & fault_va & fault_trace & error_trace & Haddr & Herror & _).
      exfalso. eapply scalar_error_result_cannot_succeed. exact Herror.
  - exfalso. eapply scalar_error_result_cannot_succeed. exact Hrest.
Qed.
