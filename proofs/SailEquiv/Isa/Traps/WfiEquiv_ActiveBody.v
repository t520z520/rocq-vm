From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ActiveOpImm
  ClockBridge PCBridge WfiEquiv RamReadAdapter.

Open Scope Z_scope.

Definition wfi_base_word := Z_to_bv 32 0x10500073.

Lemma sail_decode_wfi_base_word :
  Sail.ext_decode wfi_base_word = ST.returnM (ST.WFI tt).
Proof. vm_compute. reflexivity. Qed.

Theorem sail_run_hart_active_wfi base size s ram step_no reentrant
    t_irq t_reenter t_fetch :
  let s_body := put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4) in
  ST.register_lookup sail_priv_reg s = ST.Machine \/
    ST.register_lookup sail_priv_reg s = ST.Supervisor ->
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_Base wfi_base_word) (s, ram) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.run_hart_active step_no) (s, ram)
    (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI,
      active_base_instruction_info s wfi_base_word (ST.WFI tt) reentrant))
    (s_body, ram) tr.
Proof.
  intros s_body Hpriv Hirq Hreenter Hfetch Help.
  assert (Hbody_priv : ST.register_lookup sail_priv_reg s_body =
    ST.register_lookup sail_priv_reg s).
  { unfold s_body, put_sail_nextpc. apply register_lookup_set_other. reflexivity. }
  assert (Hbody : exists tr, sail_run (with_registers reject_effects)
    (Sail.execute_WFI tt) s_body (ST.Enter_Wait ST.WAIT_WFI) s_body tr).
  { destruct Hpriv as [Hm | Hs].
    - apply sail_execute_WFI_machine_runs. change (ST.register_lookup sail_priv_reg s_body = ST.Machine).
      now rewrite Hbody_priv.
    - apply sail_execute_WFI_supervisor_runs. change (ST.register_lookup sail_priv_reg s_body = ST.Supervisor).
      now rewrite Hbody_priv. }
  destruct Hbody as [tr Hbody].
  eapply sail_run_hart_active_base_direct;
    [exact Hirq | exact Hreenter | exact Hfetch | apply sail_decode_wfi_base_word |
      exact Help | exact I |].
  apply register_run_embeds_into_ram_reads. exact Hbody.
Qed.
