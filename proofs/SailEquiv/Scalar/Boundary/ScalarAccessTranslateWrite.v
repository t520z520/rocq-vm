(** * Successful generated translated scalar writes *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun.

Import ListNotations.
Open Scope Z_scope.

Lemma sail_mem_write_from_checked_scalar {S} (handle : effect_handler_on S)
    (pa : paddr) width priv pbmt state state' (value : mword (8 * width)) trace :
  sail_run handle
    (Sail.checked_mem_write (ST.Physaddr pa) width value (ST.Store ST.Data) pbmt priv
      tt false false false)
    state (Values.Ok true) state' trace ->
  sail_run handle
    (Sail.mem_write_value (ST.Physaddr pa) width value priv (ST.Store ST.Data) pbmt
      false false false)
    state (Values.Ok true) state' trace.
Proof.
  intro Hwrite. replace trace with (trace ++ []) by now rewrite app_nil_r.
  unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
  eapply sail_run_bind with (tr1 := trace) (tr2 := []); [exact Hwrite | constructor].
Qed.

Theorem sail_translate_and_write_scalar_ram {S} (handle : effect_handler_on S)
    (va : vaddr) (pa : paddr) width (value : mword (8 * width)) ai pbmt meta
    state translated final translate_trace announce_trace store_trace :
  let priv := ST.AccessInfo_eff_privilege ai in
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) priv)
    state (Values.Ok (ST.Physaddr pa, pbmt, meta)) translated translate_trace ->
  sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) width priv (ST.Store ST.Data) pbmt
      false false false)
    translated (Values.Ok tt) translated announce_trace ->
  sail_run handle (Sail.checked_mem_write (ST.Physaddr pa) width value (ST.Store ST.Data)
      pbmt priv tt false false false)
    translated (Values.Ok true) final store_trace ->
  sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) width value (ST.Store ST.Data) ai
      false false false)
    state (Values.Ok true) final (translate_trace ++ announce_trace ++ store_trace).
Proof.
  intros priv Htranslate Hannounce Hstore.
  unfold Sail.translate_and_write_value.
  eapply sail_run_bind; [exact Htranslate |].
  cbn beta iota zeta.
  assert (Hand : forall m : ST.M bool,
    ST.Defs.and_boolM (ST.returnM false) m = ST.returnM false) by reflexivity.
  assert (Hbind : forall {A B} (a : A) (k : A -> ST.M B),
    ST.Defs.bind (ST.returnM a) k = k a) by reflexivity.
  rewrite Hand, Hbind. cbn beta iota.
  eapply sail_run_bind; [exact Hannounce |].
  rewrite <- (app_nil_r store_trace).
  eapply sail_run_bind with (tr1 := store_trace) (tr2 := []);
    [apply sail_mem_write_from_checked_scalar; exact Hstore | constructor].
Qed.

Theorem sail_translate_and_write_scalar_translation_fault {S} (handle : effect_handler_on S)
    (va : vaddr) width (value : mword (8 * width)) ai ctx
    state translated final outcome translate_trace trap_trace :
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    state (Values.Err (ctx, tt)) translated translate_trace ->
  sail_run handle (Sail.trap ctx) translated outcome final trap_trace ->
  sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) width value (ST.Store ST.Data) ai
      false false false)
    state (Values.Err outcome) final (translate_trace ++ trap_trace).
Proof.
  intros Htranslate Htrap. unfold Sail.translate_and_write_value.
  eapply sail_run_bind; [exact Htranslate |].
  cbn beta iota zeta. rewrite <- (app_nil_r trap_trace).
  eapply sail_run_bind; [exact Htrap | constructor].
Qed.
