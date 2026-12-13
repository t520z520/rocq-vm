(** * Classify failures of an ordinary generated translated STORE value phase *)
From Stdlib Require Import List Program.Equality.
From SailStdpp Require Import Values.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailRunDeterminism ScalarAccessReadRunInversion ScalarAccessWriteRunInversion.

Import ListNotations.

Lemma scalar_trap_run_result_is_trap {S} (handle : effect_handler_on S)
    ctx state outcome final trace :
  sail_run handle (Sail.trap ctx) state outcome final trace ->
  exists priv pc, outcome = ST.Trap (priv, ctx, pc).
Proof.
  unfold Sail.trap. intro Hrun.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (priv_state & priv & tpriv & rest & Hpriv & Hrest & Htrace).
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrest)
    as (pc_state & pc & tpc & done & Hpc & Hdone & Hsuffix).
  dependent destruction Hdone. eexists; eexists; reflexivity.
Qed.

Lemma scalar_memory_exception_run_result_is_trap {S} (handle : effect_handler_on S)
    exception address ai state outcome final trace :
  sail_run handle (Sail.memory_exception exception address ai)
    state outcome final trace ->
  exists priv ctx pc,
    outcome = ST.Trap (priv, ctx, pc).
Proof.
  unfold Sail.memory_exception. intro Hrun.
  destruct (scalar_trap_run_result_is_trap handle
    (Sail.mem_exception_context exception address ai) state outcome final trace Hrun)
    as (priv & pc & Hresult).
  exists priv, (Sail.mem_exception_context exception address ai), pc. exact Hresult.
Qed.

Lemma scalar_trap_error_return_is_trap {S} (handle : effect_handler_on S)
    ctx state outcome final trace :
  sail_run handle
    (ST.Defs.bind (Sail.trap ctx)
      (fun trapped => ST.returnM (@Values.Err bool ST.ExecutionResult trapped)))
    state (Values.Err outcome) final trace ->
  exists priv pc, outcome = ST.Trap (priv, ctx, pc).
Proof.
  intro Hrun.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (trapped_state & trapped & ttrap & tail & Htrap & Hdone & Htrace).
  destruct (scalar_trap_run_result_is_trap handle ctx state trapped trapped_state ttrap Htrap)
    as (priv & pc & Hresult).
  dependent destruction Hdone.
  exists priv, pc. exact Hresult.
Qed.

Lemma scalar_mem_exception_after_addr_is_trap {S} (handle : effect_handler_on S)
    ai va pa bad exception state outcome final trace :
  sail_run handle
    (ST.Defs.bind (Sail.exception_vaddr ai va pa bad)
      (fun fault_va =>
        ST.Defs.bind (Sail.memory_exception exception fault_va ai)
          (fun trapped => ST.returnM (@Values.Err bool ST.ExecutionResult trapped))))
    state (Values.Err outcome) final trace ->
  exists priv ctx pc, outcome = ST.Trap (priv, ctx, pc).
Proof.
  intro Hrun.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (addressed & fault_va & taddr & rest & Haddr & Hrest & Htrace).
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrest)
    as (exception_state & trapped & texception & tail & Hexception & Hdone & Hsuffix).
  destruct (scalar_memory_exception_run_result_is_trap handle exception fault_va ai
    addressed trapped exception_state texception Hexception)
    as (priv & ctx & pc & Hresult).
  dependent destruction Hdone.
  exists priv, ctx, pc. exact Hresult.
Qed.

Theorem sail_translate_and_write_regular_error_is_trap {S} (handle : effect_handler_on S)
    va width (value : mword (8 * width)) ai state outcome final trace :
  sail_run handle
    (Sail.translate_and_write_value va width value (ST.Store ST.Data) ai false false false)
    state (Values.Err outcome) final trace ->
  exists priv ctx pc, outcome = ST.Trap (priv, ctx, pc).
Proof.
  unfold Sail.translate_and_write_value. intro Hrun.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (translated & translation & twalk & rest & Htranslation & Hrest & Htrace).
  destruct translation as [[[pa pbmt] []]|[ctx []]]; cbn beta iota zeta in Hrest.
  - assert (Hshort : forall m : ST.M bool,
      ST.Defs.and_boolM (ST.returnM false) m = ST.returnM false) by reflexivity.
    destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrest)
      as (condition_state & condition & tcondition & branch & Hcondition & Hbranch & Hbranch_trace).
    rewrite Hshort in Hcondition.
    assert (Hcondition_value : condition = false).
    { assert (Hreturn : sail_run handle (ST.returnM false) translated false translated []).
      { constructor. }
      destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcondition Hreturn)
        as (Hvalue & Hstate & Htrace_condition).
      subst condition_state tcondition. exact Hvalue. }
    subst condition. cbn beta iota zeta in Hbranch.
    destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hbranch)
      as (write_state & ea_result & tea & after_ea & Hea & Hafter_ea & Hea_trace).
    destruct ea_result as [[]|[bad exception]]; cbn beta iota zeta in Hafter_ea.
    + destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hafter_ea)
        as (value_state & value_result & tvalue & after_value & Hvalue & Hafter_value & Hvalue_trace).
      destruct value_result as [written|[fault_pa fault_exception]]; cbn beta iota zeta in Hafter_value.
      * dependent destruction Hafter_value.
      * eapply scalar_mem_exception_after_addr_is_trap. exact Hafter_value.
    + eapply scalar_mem_exception_after_addr_is_trap. exact Hafter_ea.
  - destruct (scalar_trap_error_return_is_trap handle ctx translated outcome final rest Hrest)
      as (priv & pc & Hresult).
    exists priv, ctx, pc. exact Hresult.
Qed.
