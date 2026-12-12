(** * Slot-16 trace certificates for synchronous instruction decode and execute *)
From Stdlib Require Import List.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge
  EcallEbreakEquiv EcallEbreakEquiv_ActiveMacro ScalarAccessPmpSlot16Trace.
Import ListNotations.

Lemma sail_decode_sync_instruction_slot16_safe_run s k :
  sail_run (with_registers reject_effects)
    (Sail.ext_decode (sync_instruction_word k)) s (sync_instruction_ast k) s [].
Proof.
  rewrite sail_decode_sync_instruction. constructor.
Qed.

Lemma sail_execute_sync_instruction_slot16_safe_run s k :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.execute (sync_instruction_ast k)) s
    (ST.Trap (ST.Machine, sync_instruction_context k (sail_pc s), sail_pc s)) s tr /\
  Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intro Hpriv. destruct k.
  - eexists. split.
    + eapply run_sail_sound with (fuel := 5%nat).
      change (Sail.execute (sync_instruction_ast MachineEcall)) with
        (Sail.execute_ECALL tt).
      unfold Sail.execute_ECALL, sync_instruction_context, ecall_ctx, ecall_type, sail_pc.
      cbn [run_sail with_registers reject_effects ST.Defs.bind ST.Defs.bind0
        ST.Interface.iMon_bind ST.Defs.read_reg ST.Defs.write_reg
        ST.returnM ST.Defs.returnm Sail.trap].
      change (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = ST.Machine)
        in Hpriv. rewrite Hpriv. reflexivity.
    + repeat constructor.
  - eexists. split.
    + eapply run_sail_sound with (fuel := 6%nat).
      change (Sail.execute (sync_instruction_ast MachineEbreak)) with
        (Sail.execute_EBREAK tt).
      unfold Sail.execute_EBREAK, sync_instruction_context, ebreak_ctx,
        Sail.exception_context, sail_pc.
      cbn [run_sail with_registers reject_effects ST.Defs.bind ST.Defs.bind0
        ST.Interface.iMon_bind ST.Defs.read_reg ST.Defs.write_reg
        ST.returnM ST.Defs.returnm Sail.trap Sail.inVirtualPrivilege
        Sail.privLevel_is_virtual].
      change (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = ST.Machine)
        in Hpriv. rewrite Hpriv. reflexivity.
    + repeat constructor.
Qed.
