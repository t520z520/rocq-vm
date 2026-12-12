(** * Slot 16 safety for the active phase of the reset custom CSR.

    This specializes CSRRS x0,x0 at CSR 0x7ff.  Its CSR source read is
    x0 and thus has an empty effect trace; only the ordinary current
    privilege register read remains in doCSR.
*)
From stdpp Require Import bitvector.definitions.
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import ActiveOpImm.
From RocqVMProofs.SailEquiv Require Import PCBridge.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import CsrExecCore.
From RocqVMProofs.SailEquiv Require Import CsrEquiv_DecodeMscratch.
From RocqVMProofs.SailEquiv Require Import XRegBridge.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPmaRangeComposition.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPmpSlot16Trace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveBaseSlot16Trace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessInterruptSlot16Trace.
Import ListNotations.
Open Scope Z_scope.

Local Lemma ground_read_reg_slot16_safe fallback s r :
  exists tr, sail_run (with_registers fallback) (ST.Defs.read_reg r)
    s (ST.register_lookup r s) s tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  eexists. split.
  - eapply run_sail_sound with (fuel := 2%nat).
    cbn [run_sail with_registers ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind
      ST.Defs.returnm ST.returnM ST.Defs.read_reg]. reflexivity.
  - repeat constructor.
Qed.

Local Lemma ground_custom_csr_doCSR_denied_slot16_safe fallback s
    (Hdenied : Sail.check_CSR_result (Z_to_bv 12 0x7ff)
      (ST.register_lookup sail_priv_reg s) ST.CSRRead = ST.returnM (ST.CSR_Illegal tt)) :
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (Z_to_bv 12 0x7ff) (Sail.zero_reg)
      (ST.Regidx (Z_to_bv 5 0)) ST.CSRRS ST.CSRRead)
    s (ST.Illegal_Instruction tt) s tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  destruct (ground_read_reg_slot16_safe fallback s sail_priv_reg) as (tp & Hp & Hsafe).
  exists (tp ++ []). split.
  - unfold Sail.doCSR. eapply sail_run_bind; [exact Hp|].
    cbn beta iota zeta. unfold Sail.csr_access_type. cbn.
    rewrite Hdenied. constructor.
  - now rewrite app_nil_r.
Qed.

Local Lemma ground_custom_csr_execute_slot16_safe fallback s
    (Hdenied : Sail.check_CSR_result (Z_to_bv 12 0x7ff)
      (ST.register_lookup sail_priv_reg s) ST.CSRRead = ST.returnM (ST.CSR_Illegal tt)) :
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (sail_csr_decoded (Z_to_bv 12 0x7ff) (Z_to_bv 5 0)
      (Z_to_bv 5 0) false ST.CSRRS))
    s (ST.Illegal_Instruction tt) s tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  unfold sail_csr_decoded. rewrite execute_csr_reg_shape, execute_CSRReg_shape.
  rewrite sail_rX_bits_shape.
  (* x0 has no backing register; rX_bits x0 reduces to returnM zero_reg. *)
  assert (Hzero : sail_xreg (Z_to_bv 5 0) = None) by (apply sail_xreg_none; reflexivity).
  rewrite Hzero.
  destruct (ground_custom_csr_doCSR_denied_slot16_safe fallback s Hdenied)
    as (tc & Hc & Hsafe_c).
  exists tc. split.
  - exact Hc.
  - exact Hsafe_c.
Qed.

Theorem sail_scalar_ground_csr_denied_active_slot16_safe_run board step_no s mem fetched fetched_mem
    reentrant t_dispatch t_reenter t_fetch :
  let effects := sail_scalar_physical_effects board in
  let priv := ST.register_lookup sail_priv_reg s in
  let raw := Z_to_bv 32 0x7ff02073 in
  let instruction := sail_csr_decoded (Z_to_bv 12 0x7ff) (Z_to_bv 5 0) (Z_to_bv 5 0) false ST.CSRRS in
  let execution := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  Sail.ext_decode raw = ST.returnM instruction ->
  sail_run effects (Sail.dispatchInterrupt priv) (s, mem) None (s, mem) t_dispatch ->
  Forall scalar_pmp_slot16_event_safe t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint priv)
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (s, mem) (ST.F_Base raw) (fetched, fetched_mem) t_fetch ->
  Forall scalar_pmp_slot16_event_safe t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  Sail.check_CSR_result (Z_to_bv 12 0x7ff)
    (ST.register_lookup sail_priv_reg execution) ST.CSRRead = ST.returnM (ST.CSR_Illegal tt) ->
  exists trace, sail_run effects (Sail.run_hart_active step_no) (s, mem)
    (ST.Step_Execute (ST.Illegal_Instruction tt,
      active_base_instruction_info s raw instruction reentrant))
    (execution, fetched_mem) trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros effects priv raw instruction execution Hdecode Hdispatch Hsafe_dispatch Hreenter
    Hfetch Hsafe_fetch Help Hdenied.
  pose proof (sail_scalar_breakpoint_reentrance_slot16_safe_trace _ _ _ _ _ _ _ Hreenter)
    as Hsafe_reenter.
  destruct (ground_custom_csr_execute_slot16_safe reject_effects execution Hdenied)
    as (t_exec & Hexec & Hsafe_exec).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board fetched_mem _ _ _ _ _ _ Hexec) as Hphysical.
  assert (Hdecode_run : sail_run effects (Sail.ext_decode raw)
      (fetched, fetched_mem) instruction (fetched, fetched_mem) []).
  { rewrite Hdecode. constructor. }
  exact (sail_run_hart_active_scalar_base_slot16_safe effects
    ltac:(intros T e [regs memory]; reflexivity) ltac:(reflexivity) ltac:(reflexivity)
    s mem fetched fetched_mem fetched fetched_mem execution fetched_mem step_no raw instruction
    reentrant t_dispatch t_reenter t_fetch [] t_exec
    (outcome := ST.Illegal_Instruction tt) Hdispatch Hreenter Hfetch Hdecode_run Help I
    Hphysical Hsafe_dispatch Hsafe_reenter Hsafe_fetch (Forall_nil _) Hsafe_exec).
Qed.
