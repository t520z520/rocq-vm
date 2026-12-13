From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailIrqUpdate ClockBridge PCBridge RamReadAdapter ActiveOpImm
  IrqEquivTimerProfile IrqEquivTrapBoundary TrapEquivEntry EcallEbreakEquiv
  EcallEbreakEquiv_TrapDispatch.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Inductive MachineSyncInstruction :=
| MachineEcall
| MachineEbreak.

Definition sync_instruction_word (k : MachineSyncInstruction) : word32 :=
  match k with
  | MachineEcall => Z_to_bv 32 0x00000073
  | MachineEbreak => Z_to_bv 32 0x00100073
  end.

Definition sync_instruction_ast (k : MachineSyncInstruction) : ST.instruction :=
  match k with
  | MachineEcall => ST.ECALL tt
  | MachineEbreak => ST.EBREAK tt
  end.

Definition sync_instruction_context k pc :=
  match k with
  | MachineEcall => ecall_ctx ST.Machine
  | MachineEbreak => ebreak_ctx ST.Machine pc
  end.

Definition sync_instruction_cause k : Z :=
  match k with MachineEcall => 11 | MachineEbreak => 3 end.

Definition sync_instruction_tval k pc : word64 :=
  match k with
  | MachineEcall => MachineWord.zeros 64
  | MachineEbreak => pc
  end.

Lemma sail_decode_sync_instruction k :
  Sail.ext_decode (sync_instruction_word k) = ST.returnM (sync_instruction_ast k).
Proof. destruct k; vm_compute; reflexivity. Qed.

Theorem sail_run_hart_active_machine_sync base size s ram step_no k reentrant
    t_irq t_reenter t_fetch :
  let pc := sail_pc s in
  let body := put_sail_nextpc s (@add_vec_int 64 pc 4) in
  let info := active_base_instruction_info s (sync_instruction_word k)
    (sync_instruction_ast k) reentrant in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size)
    (Sail.fetch tt) (s, ram) (ST.F_Base (sync_instruction_word k)) (s, ram) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram) (ST.Step_Execute (ST.Trap (ST.Machine, sync_instruction_context k pc, pc), info))
    (body, ram) tr.
Proof.
  intros pc body info Hpriv Hirq Hreenter Hfetch Help.
  assert (Hbody_priv : ST.register_lookup sail_priv_reg_eb body = ST.Machine).
  { unfold body, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    exact Hpriv. }
  assert (Hbody_pc : ST.register_lookup sail_pc_reg body = pc).
  { unfold body. apply sail_pc_put_nextpc. }
  assert (Hexecute : exists tr, sail_run (with_registers reject_effects)
    (Sail.execute (sync_instruction_ast k)) body
    (ST.Trap (ST.Machine, sync_instruction_context k pc, pc)) body tr).
  { destruct k.
    - destruct (sail_execute_ECALL_runs body ST.Machine Hbody_priv) as [tr Hrun].
      rewrite Hbody_pc in Hrun. now exists tr.
    - destruct (sail_execute_EBREAK_runs body ST.Machine Hbody_priv) as [tr Hrun].
      rewrite Hbody_pc in Hrun. now exists tr. }
  destruct Hexecute as [tr Hexecute].
  eapply sail_run_hart_active_base_direct;
    [exact Hirq | exact Hreenter | exact Hfetch | apply sail_decode_sync_instruction |
      exact Help | exact I |].
  exact (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ tr Hexecute).
Qed.

Lemma sail_machine_sync_trap_inner_runs k s pc dest :
  Sail.tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg s)
    (Z_to_bv 64 (sync_instruction_cause k)) = Some dest ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Machine (ST.Exception (sync_instruction_context k pc)) pc)
    s dest (sync_write_state s pc (Z_to_bv 6 (sync_instruction_cause k))
      (sync_instruction_tval k pc)) tr.
Proof.
  destruct k; [apply sail_trap_handler_ecall_machine_runs |
               apply sail_trap_handler_ebreak_machine_runs].
Qed.

Local Lemma active_sync_ram_handler_order base size A (m : ST.M A) x y r tr :
  sail_run (registers_and_ram_reads base size) m x r y tr ->
  sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects)) m x r y tr.
Proof.
  apply (sail_run_embed _ _ (fun state => state)).
  intros U oc [s ram] a p' H. destruct oc; exact H.
Qed.

Theorem sail_machine_sync_active_macro base size s s_irq ram step_no exit_wait k reentrant
    dest t_update t_irq t_reenter t_fetch :
  let sampled := sample_retirement_state s_irq in
  let pc := sail_pc sampled in
  let body := put_sail_nextpc sampled (@add_vec_int 64 pc 4) in
  let handler_end := put_sail_nextpc
    (sync_write_state body pc (Z_to_bv 6 (sync_instruction_cause k))
      (sync_instruction_tval k pc)) dest in
  sail_run (registers_and_ram_reads base size) (Sail.update_mip tt)
    (s, ram) tt (s_irq, ram) t_update ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None ->
  ST.register_lookup sail_priv_reg sampled = ST.Machine ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa sampled)) ('b"1") = true ->
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, ram) None (sampled, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, ram) reentrant (sampled, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (sampled, ram) (ST.F_Base (sync_instruction_word k)) (sampled, ram) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) sampled = ('b"0") ->
  Sail.tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg sampled)
    (Z_to_bv 64 (sync_instruction_cause k)) = Some dest ->
  exists tr,
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false
      (tick_clock_state (interrupt_try_step_state handler_end)) ram tr.
Proof.
  intros sampled pc body handler_end Hupdate Hactive Htrigger Hpriv HS
    Hirq Hreenter Hfetch Help Hdest.
  destruct (sail_run_hart_active_machine_sync base size sampled ram step_no k reentrant
    t_irq t_reenter t_fetch Hpriv Hirq Hreenter Hfetch Help) as [ta Hactive_run].
  assert (Hbody_priv : ST.register_lookup sail_priv_reg body = ST.Machine).
  { unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hbody_S : @eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
  { unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hbody_dest : Sail.tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg body)
      (Z_to_bv 64 (sync_instruction_cause k)) = Some dest).
  { unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  destruct (sail_machine_sync_trap_inner_runs k body pc dest Hbody_dest) as [ti Hinner].
  set (info := active_base_instruction_info sampled (sync_instruction_word k)
    (sync_instruction_ast k) reentrant) in *.
  destruct (sail_machine_execute_trap_handler_from_inner body
    (sync_instruction_context k pc) pc dest _ info ti Hbody_priv Hbody_S Hinner)
    as [th Hhandler].
  assert (Hhandler_active :
    ST.register_lookup SailPostlude.sail_hart_state_reg handler_end = ST.HART_ACTIVE tt).
  { unfold handler_end, body.
    unfold put_sail_nextpc at 1.
    rewrite register_lookup_set_other by reflexivity.
    rewrite sync_write_state_frame by (intro Hneq; discriminate Hneq).
    unfold put_sail_nextpc, sampled.
    now rewrite register_lookup_set_other, sample_retirement_lookup_other by reflexivity. }
  assert (Hhandler_trigger :
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg handler_end = None).
  { unfold handler_end, body.
    unfold put_sail_nextpc at 1.
    rewrite register_lookup_set_other by reflexivity.
    rewrite sync_write_state_frame by (intro Hneq; discriminate Hneq).
    unfold put_sail_nextpc, sampled.
    now rewrite register_lookup_set_other, sample_retirement_lookup_other by reflexivity. }
  apply (sail_macro_active_trap_from_handler
    (with_plain_ram_reads base size reject_effects) step_no exit_wait
    s ram s_irq ram body ram handler_end ram ST.Machine
    (sync_instruction_context k pc) pc info t_update ta th).
  - exact (active_sync_ram_handler_order base size _ _ _ _ _ _ Hupdate).
  - exact Hactive.
  - exact (active_sync_ram_handler_order base size _ _ _ _ _ _ Hactive_run).
  - apply active_sync_ram_handler_order.
    exact (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hhandler).
  - exact Hhandler_active.
  - exact Hhandler_trigger.
Qed.
