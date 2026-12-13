From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailMacro SailIrqUpdate ClockBridge PCBridge RamReadAdapter RvcDecode
  RvcAddiComposition EcallEbreakEquiv EcallEbreakEquiv_TrapDispatch
  EcallEbreakEquiv_ActiveMacro EcallEbreakEquiv_CDecode
  JumpAlignment IrqEquivTimerProfile IrqEquivTrapBoundary TrapEquivEntry.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Definition c_ebreak_half : word16 := Z_to_bv 16 0x9002.
Definition c_ebreak_instruction : ST.instruction := ST.C_EBREAK tt.
Definition c_ebreak_redirected : ST.instruction := ST.EBREAK tt.

Lemma c_ebreak_execute_redirects :
  Sail.execute c_ebreak_instruction = ST.returnM (ST.ExecuteAs c_ebreak_redirected).
Proof. vm_compute. reflexivity. Qed.

Definition c_ebreak_active_info s reentrant : ST.instr_info :=
  active_rvc_redirect_info c_ebreak_half s c_ebreak_instruction
    c_ebreak_redirected reentrant.

Local Lemma c_ebreak_ram_handler_order base size A (m : ST.M A) x y r tr :
  sail_run (registers_and_ram_reads base size) m x r y tr ->
  sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    m x r y tr.
Proof.
  apply (sail_run_embed _ _ (fun state => state)).
  intros U oc [s ram] a p' H. destruct oc; exact H.
Qed.

Theorem sail_run_hart_active_c_ebreak_trap base size s ram step_no reentrant
    t_irq t_reenter t_fetch t_decode :
  ST.register_lookup sail_priv_reg_eb s = ST.Machine ->
  sail_misa_c_enabled s ->
  sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed c_ebreak_half) s c_ebreak_instruction s t_decode ->
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_RVC c_ebreak_half) (s, ram) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute
      (ST.Trap (ST.Machine, ebreak_ctx ST.Machine (sail_pc s), sail_pc s),
       c_ebreak_active_info s reentrant))
    (put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 2), ram) tr.
Proof.
  intros Hpriv Hc Hdecode Hirq Hreenter Hfetch Help.
  assert (Hpriv_eb : ST.register_lookup sail_priv_reg_eb
      (put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 2)) = ST.Machine).
  { unfold put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  destruct (sail_execute_EBREAK_runs
    (put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 2)) ST.Machine Hpriv_eb)
    as [te He].
  assert (Hpc : ST.register_lookup sail_pc_reg
      (put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 2)) = sail_pc s)
    by apply sail_pc_put_nextpc.
  rewrite Hpc in He.
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ He) as Herun.
  eapply sail_run_hart_active_rvc_redirect with
    (half := c_ebreak_half) (ins := c_ebreak_instruction)
    (redirected := c_ebreak_redirected)
    (result := ST.Trap (ST.Machine, ebreak_ctx ST.Machine (sail_pc s), sail_pc s))
    (s_final := put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 2))
    (t_redirect := te).
  - exact Hc.
  - now exists t_decode.
  - exact c_ebreak_execute_redirects.
  - exact Hirq.
  - exact Hreenter.
  - exact Hfetch.
  - exact Help.
  - exact Herun.
Qed.

Theorem c_ebreak_active_macro_from_handler base size s ram step_no exit_wait
    s_irq dest reentrant t_update t_irq t_reenter t_fetch t_decode t_handler :
  sail_run (registers_and_ram_reads base size) (Sail.update_mip tt)
    (s, ram) tt (s_irq, ram) t_update ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  let sampled := sample_retirement_state s_irq in
  ST.register_lookup sail_priv_reg_eb sampled = ST.Machine ->
  sail_misa_c_enabled sampled ->
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, ram) None (sampled, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, ram) reentrant (sampled, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (sampled, ram) (ST.F_RVC c_ebreak_half) (sampled, ram) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) sampled = ('b"0") ->
  sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed c_ebreak_half) sampled c_ebreak_instruction sampled t_decode ->
  let body := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 2) in
  let trap_state := sync_write_state body (sail_pc sampled) (Z_to_bv 6 3) (sail_pc sampled) in
  let handler_end := put_sail_nextpc trap_state dest in
  sail_run (with_registers reject_effects)
    (ST.Defs.bind
       (Sail.transform_exception_context (ebreak_ctx ST.Machine (sail_pc sampled))
          (c_ebreak_active_info sampled reentrant))
       (fun ctx' => ST.Defs.bind
         (Sail.exception_handler ST.Machine ctx' (sail_pc sampled)) Sail.set_next_pc))
    body tt (put_sail_nextpc
      (sync_write_state body (sail_pc sampled) (Z_to_bv 6 3) (sail_pc sampled)) dest)
    t_handler ->
  ST.register_lookup SailPostlude.sail_hart_state_reg handler_end = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg handler_end = None ->
  exists tr, sail_macro_step
    (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    step_no exit_wait (fun _ => true) s ram false
    (tick_clock_state (interrupt_try_step_state handler_end)) ram tr.
Proof.
  intros Hupdate Hactive sampled Hpriv Hc Hirq Hreenter Hfetch Help
    Hdecode body trap_state handler_end Hhandler Hafter Hno_trigger.
  assert (Hbody : exists tr, sail_run (registers_and_ram_reads base size)
      (Sail.run_hart_active step_no) (sampled, ram)
      (ST.Step_Execute
        (ST.Trap (ST.Machine, ebreak_ctx ST.Machine (sail_pc sampled), sail_pc sampled),
         c_ebreak_active_info sampled reentrant)) (body, ram) tr).
  { unfold body. eapply sail_run_hart_active_c_ebreak_trap; eassumption. }
  destruct Hbody as [tb Hbody].
  apply (sail_macro_active_trap_from_handler
    (with_plain_ram_reads base size reject_effects) step_no exit_wait
    s ram s_irq ram body ram handler_end ram ST.Machine
    (ebreak_ctx ST.Machine (sail_pc sampled)) (sail_pc sampled)
    (c_ebreak_active_info sampled reentrant) t_update tb t_handler).
  - exact (c_ebreak_ram_handler_order base size _ _ _ _ _ _ Hupdate).
  - exact Hactive.
  - exact (c_ebreak_ram_handler_order base size _ _ _ _ _ _ Hbody).
  - apply c_ebreak_ram_handler_order.
    apply register_run_embeds_into_ram_reads. exact Hhandler.
  - exact Hafter.
  - exact Hno_trigger.
Qed.

Theorem sail_machine_c_ebreak_active_macro base size s s_irq ram step_no exit_wait
    reentrant dest t_update t_irq t_reenter t_fetch :
  let sampled := sample_retirement_state s_irq in
  let pc := sail_pc sampled in
  let body := put_sail_nextpc sampled (@add_vec_int 64 pc 2) in
  let handler_end := put_sail_nextpc
    (sync_write_state body pc (Z_to_bv 6 3) pc) dest in
  sail_run (registers_and_ram_reads base size) (Sail.update_mip tt)
    (s, ram) tt (s_irq, ram) t_update ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None ->
  ST.register_lookup sail_priv_reg sampled = ST.Machine ->
  ST.register_lookup sail_r_misa sampled = rva20s64_misa ->
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, ram) None (sampled, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, ram) reentrant (sampled, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (sampled, ram) (ST.F_RVC c_ebreak_half) (sampled, ram) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) sampled = ('b"0") ->
  Sail.tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg sampled)
    (Z_to_bv 64 3) = Some dest ->
  exists tr, sail_macro_step
    (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    step_no exit_wait (fun _ => true) s ram false
    (tick_clock_state (interrupt_try_step_state handler_end)) ram tr.
Proof.
  intros sampled pc body handler_end Hupdate Hactive Htrigger Hpriv Hmisa
    Hirq Hreenter Hfetch Help Hdest.
  assert (Hc : sail_misa_c_enabled sampled).
  { unfold sail_misa_c_enabled.
    change (Sail._get_Misa_C (ST.register_lookup sail_r_misa sampled) = Z_to_bv 1 1).
    rewrite Hmisa. apply bv_eq. vm_compute. reflexivity. }
  destruct (sail_decode_c_ebreak_configured sampled Hmisa) as [td Hdecode].
  assert (Hbody_priv : ST.register_lookup sail_priv_reg body = ST.Machine).
  { unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hbody_S : @eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
  { unfold body, put_sail_nextpc.
    rewrite register_lookup_set_other by reflexivity.
    rewrite Hmisa. vm_compute. reflexivity. }
  assert (Hbody_dest : Sail.tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg body)
      (Z_to_bv 64 3) = Some dest).
  { unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  destruct (sail_trap_handler_ebreak_machine_runs body pc dest Hbody_dest) as [ti Hinner].
  destruct (sail_machine_execute_trap_handler_from_inner body
    (ebreak_ctx ST.Machine pc) pc dest _ (c_ebreak_active_info sampled reentrant)
    ti Hbody_priv Hbody_S Hinner) as [th Hhandler].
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
  apply (c_ebreak_active_macro_from_handler base size s ram step_no exit_wait
    s_irq dest reentrant t_update t_irq t_reenter t_fetch td th);
    eassumption.
Qed.
