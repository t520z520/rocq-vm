(** * Actual WFI instruction-body and active trace safety *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge PCBridge ActiveOpImm
  WfiEquiv WfiEquiv_ActiveBody SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  ScalarAccessPmpSlot16Trace ScalarAccessActiveBaseSlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Lemma sail_execute_wfi_enter_slot16_safe s :
  ST.register_lookup sail_priv_reg s = ST.Machine \/
  ST.register_lookup sail_priv_reg s = ST.Supervisor ->
  exists trace, sail_run (with_registers reject_effects) (Sail.execute_WFI tt)
    s (ST.Enter_Wait ST.WAIT_WFI) s trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros [Hpriv | Hpriv].
  all: eexists; split; [|shelve].
  all: eapply run_sail_sound with (fuel := 3%nat).
  all: unfold Sail.execute_WFI.
  all: cbn [run_sail with_registers ST.Defs.bind ST.Interface.iMon_bind
    ST.Defs.read_reg ST.returnM ST.Defs.returnm].
  all: unfold sail_priv_reg in Hpriv; rewrite Hpriv; reflexivity.
  Unshelve. all: repeat constructor.
Qed.

Theorem sail_scalar_wfi_entry_active_slot16_safe board step_no s mem
    reentrant t_dispatch t_reenter t_fetch :
  let effects := sail_scalar_physical_effects board in
  let body := put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4) in
  ST.register_lookup sail_priv_reg s = ST.Machine \/
  ST.register_lookup sail_priv_reg s = ST.Supervisor ->
  sail_run effects (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (s, mem) (ST.F_Base wfi_base_word) (s, mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  Forall scalar_pmp_slot16_event_safe t_dispatch ->
  Forall scalar_pmp_slot16_event_safe t_reenter ->
  Forall scalar_pmp_slot16_event_safe t_fetch ->
  exists trace, sail_run effects (Sail.run_hart_active step_no)
    (s, mem)
    (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI,
      active_base_instruction_info s wfi_base_word (ST.WFI tt) reentrant))
    (body, mem) trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros effects body Hpriv Hdispatch Hreenter Hfetch Help Hsafe_dispatch Hsafe_reenter Hsafe_fetch.
  assert (Hbody_priv : ST.register_lookup sail_priv_reg body = ST.register_lookup sail_priv_reg s).
  { unfold body, put_sail_nextpc. apply register_lookup_set_other. reflexivity. }
  destruct (sail_execute_wfi_enter_slot16_safe body ltac:(now rewrite Hbody_priv))
    as (t_exec & Hexec & Hsafe_exec).
  assert (Hdecode : sail_run effects (Sail.ext_decode wfi_base_word) (s, mem) (ST.WFI tt) (s, mem) []).
  { rewrite sail_decode_wfi_base_word. constructor. }
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexec) as Hexec_physical.
  exact (sail_run_hart_active_scalar_base_slot16_safe effects
    ltac:(intros T e [regs memory]; reflexivity) ltac:(reflexivity) ltac:(reflexivity)
    s mem s mem s mem body mem step_no wfi_base_word (ST.WFI tt)
    reentrant t_dispatch t_reenter t_fetch [] t_exec (outcome := ST.Enter_Wait ST.WAIT_WFI)
    Hdispatch Hreenter Hfetch Hdecode Help I Hexec_physical
    Hsafe_dispatch Hsafe_reenter Hsafe_fetch (Forall_nil _) Hsafe_exec).
Qed.
