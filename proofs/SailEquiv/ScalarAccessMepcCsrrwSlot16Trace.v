(** * CSRRW mepc with x0 as destination cannot write the packed PMP vector *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism XRegBridge
  CsrExecCore CsrComposition CsrEquiv_DecodeMscratch ClockBridge CsrEquiv_TrapCsrs
  CsrEquiv_PlainRw TrapEquivEntry SailScalarPhysicalBus ScalarAccessEpcWrite
  ScalarAccessPmaRangeComposition ScalarAccessPmpSlot16Trace ScalarAccessPmpcfgCsrrwSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Local Lemma scalar_mepc_write_slot16_run s value :
  exists trace, sail_run (with_registers reject_effects)
    (Sail.write_CSR trap_mepc_addr value) s
    (@Values.Ok word64 unit (legalize_epc value)) (scalar_epc_set s false (legalize_epc value)) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  change (exists trace, sail_run (with_registers reject_effects)
    (ST.Defs.bind (Sail.set_xepc ST.Machine value)
      (fun target => ST.returnM (@Values.Ok word64 unit target))) s
    (@Values.Ok word64 unit (legalize_epc value))
    (ST.register_set trap_mepc_reg (legalize_epc value) s) trace /\
    Forall scalar_pmp_slot16_event_safe trace).
  change (Sail.set_xepc ST.Machine value) with
    (ST.Defs.bind (Sail.legalize_xepc value) (fun target =>
      ST.Defs.bind (ST.Defs.write_reg trap_mepc_reg target) (fun _ => ST.returnM target))).
  rewrite sail_legalize_xepc_agrees, bind_returnM_m.
  eexists. split.
  - econstructor; [reflexivity|constructor].
  - repeat constructor.
Qed.

Local Lemma scalar_mepc_doCSR_csrrw_x0_slot16_run s value :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.doCSR trap_mepc_addr value (ST.Regidx (Z_to_bv 5 0)) ST.CSRRW ST.CSRWrite)
    s Sail.RETIRE_SUCCESS (scalar_epc_set s false (legalize_epc value)) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hpriv.
  assert (Hp : exists trace, sail_run (with_registers reject_effects)
      (ST.Defs.read_reg sail_priv_reg) s (ST.register_lookup sail_priv_reg s) s trace /\
      Forall scalar_pmp_slot16_event_safe trace).
  { eexists. split; [econstructor; [reflexivity|constructor]|repeat constructor]. }
  destruct Hp as (tp & Hp & Hsafe_p).
  destruct (scalar_mepc_write_slot16_run s value) as (tw & Hw & Hsafe_w).
  assert (H344 : @eq_vec 12 trap_mepc_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false) by reflexivity.
  assert (H144 : @eq_vec 12 trap_mepc_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false) by reflexivity.
  exists (tp ++ tp ++ tw ++ []).
  split; [|repeat (apply Forall_app; split); assumption || constructor].
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv, check_CSR_mepc_machine_write, bind_returnM_m.
  cbn beta iota zeta. eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv, ext_check_CSR_true, sail_not_true.
  cbn beta iota zeta. rewrite H344, H144.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  rewrite generic_neq_csrwrite_self, generic_eq_csrwrite_csrread.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |].
  cbn beta iota zeta. repeat rewrite bind_returnM_m.
  rewrite sail_wX_bits_shape. cbn beta iota zeta.
  constructor.
Qed.

Theorem sail_execute_mepc_csrrw_x0_slot16 board mem s operand result final trace :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.execute (sail_csr_decoded (scalar_epc_addr false) operand (Z_to_bv 5 0) false ST.CSRRW))
    (s, mem) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hpriv Hrun.
  destruct (scalar_mepc_doCSR_csrrw_x0_slot16_run s (sail_xread s operand) Hpriv)
    as (tdo & Hdo & Hsafe_do).
  destruct (ScalarAccessPmpcfgCsrrwSlot16Trace.cfg_safe_xread reject_effects s operand)
    as (tr & Hr & Hsafe_r).
  assert (Htyped : sail_run (with_registers reject_effects)
    (Sail.execute (sail_csr_decoded (scalar_epc_addr false) operand (Z_to_bv 5 0) false ST.CSRRW))
    s Sail.RETIRE_SUCCESS (scalar_epc_set s false (legalize_epc (sail_xread s operand))) (tr ++ tdo)).
  { change (sail_run (with_registers reject_effects)
      (Sail.execute (ST.CSRReg (trap_mepc_addr, ST.Regidx operand, ST.Regidx (Z_to_bv 5 0), ST.CSRRW)))
      s Sail.RETIRE_SUCCESS (scalar_epc_set s false (legalize_epc (sail_xread s operand))) (tr ++ tdo)).
    rewrite execute_csr_reg_shape, execute_CSRReg_shape.
    eapply sail_run_bind; [exact Hr|exact Hdo]. }
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Htyped) as Hexpected.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexpected) as (_ & _ & ->).
  now apply Forall_app.
Qed.
