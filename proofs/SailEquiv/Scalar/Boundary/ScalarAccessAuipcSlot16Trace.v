(** * AUIPC's generated body preserves the packed PMP configuration *)
From Stdlib Require Import List.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge PCBridge ExecEquiv_Upper
  ScalarAccessPmpcfgCsrrwSlot16Trace ScalarAccessPmpSlot16Trace.
From stdpp Require Import bitvector.definitions.

Import ListNotations.

Theorem sail_execute_auipc_slot16_run s rd imm :
  let value := bv_add (sail_pc s) (upper_imm imm) in
  exists trace, sail_run (with_registers reject_effects)
    (Sail.execute (ST.UTYPE (imm, ST.Regidx rd, ST.AUIPC)))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd value) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intro value.
  destruct (ScalarAccessPmpcfgCsrrwSlot16Trace.cfg_safe_xwrite reject_effects s rd value)
    as (tw & Hw & Hsafe_w).
  assert (Hread : exists tr, sail_run (with_registers reject_effects) (Sail.get_arch_pc tt)
      s (sail_pc s) s tr /\ Forall scalar_pmp_slot16_event_safe tr).
  { eexists. split; [econstructor; [reflexivity|constructor]|repeat constructor]. }
  destruct Hread as (tr & Hr & Hsafe_r).
  exists ((tr ++ []) ++ (tw ++ [])).
  split.
  - change (sail_run (with_registers reject_effects)
      (Sail.execute_UTYPE imm (ST.Regidx rd) ST.AUIPC)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd value) ((tr ++ []) ++ (tw ++ []))).
    unfold Sail.execute_UTYPE.
    eapply sail_run_bind with (v := value) (s1 := s).
    + eapply sail_run_bind; [exact Hr | constructor].
    + eapply sail_run_bind; [exact Hw | constructor].
  - repeat (apply Forall_app; split); assumption || constructor.
Qed.
