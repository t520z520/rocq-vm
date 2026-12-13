(** * Generated machine-timer handler and full trap-body relation *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge PCBridge HartStateEquiv
  TrapEquivProjection TrapEquivRegisters TrapEquivEntry TrapEquivMtiRun
  IrqEquivMtiFullState IrqEquivUpdateFull PrivEquiv_MretSretMacro EcallEbreakEquiv
  IrqEquivTrapBoundary.

Open Scope Z_scope.

Lemma mti_handler_register_frame r s pc :
  r <> mcause_mti_reg ->
  r <> mstatus_reg ->
  r <> mepc_reg ->
  r <> mtval_reg ->
  r <> mtval2_reg ->
  r <> mtinst_reg ->
  r <> priv_reg ->
  ST.register_lookup r (trap_machine_post_state s pc) = ST.register_lookup r s.
Proof.
  intros Hcause Hstatus Hepc Hval Hval2 Hinst Hpriv.
  unfold trap_machine_post_state. cbn.
  repeat (rewrite register_lookup_set_other by
    (apply EcallEbreakEquiv.register_beq_false_of_neq; assumption)). reflexivity.
Qed.

Theorem scalar_sail_mti_handler_state `{FloatOps}
    h s dest :
  R_hart h s ->
  hart_priv h = PrivM ->
  Sail.tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg
    (sample_retirement_state (sail_mip_before_callback s))) mcause_mti = Some dest ->
  legalize_epc (hart_pc h) = hart_pc h ->
  bv_bit (csr_mstatus (hart_csr h)) 39 = false ->
  bv_bit (csr_mstatus (hart_csr h)) 38 = false ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  exists s_trap tr trf,
    sail_run (with_registers reject_effects)
      (Sail.trap_handler_inner ST.Machine (ST.Interrupt ST.I_M_Timer)
        (sail_pc (sample_retirement_state (sail_mip_before_callback s))))
      (sample_retirement_state (sail_mip_before_callback s)) dest s_trap tr /\
    s_trap = trap_machine_post_state
      (sample_retirement_state (sail_mip_before_callback s)) (hart_pc h) /\
    sail_run (with_registers reject_effects)
      (trap_machine_write_fragment (hart_pc h))
      (sample_retirement_state (sail_mip_before_callback s)) tt s_trap trf /\
    (exists th, sail_run (with_registers reject_effects)
      (Sail.handle_interrupt ST.I_M_Timer ST.Machine)
      (sample_retirement_state (sail_mip_before_callback s)) tt
      (put_sail_nextpc s_trap dest) th) /\
    R_hart (trap_body_hart h true 7 (Z_to_bv 64 0))
      (put_sail_pc s_trap
        (hart_pc (trap_body_hart h true 7 (Z_to_bv 64 0)))).
Proof.
  intros Hrel Hmachine Htarget Hlegal Hmpv Hgva Hsd.
  set (s_body := sample_retirement_state (sail_mip_before_callback s)).
  assert (Hbody : R_hart h s_body).
  { unfold s_body, sail_mip_before_callback. apply R_hart_sample_retirement.
    now apply R_hart_set_mip. }
  destruct (TrapEquivMtiRun.sail_trap_handler_mti_run s_body (sail_pc s_body)
    dest Htarget) as (s_trap & tr & Hhandler & Hstate & trf & Hfragment).
  assert (Hpc : hart_pc h = sail_pc s_body) by exact (rh_pc _ _ Hbody).
  assert (Hfragment_pc : sail_run (with_registers reject_effects)
      (trap_machine_write_fragment (hart_pc h)) s_body tt
      (mti_sail_trap_post s_body (hart_pc h)) trf).
  { rewrite Hstate in Hfragment. unfold mti_sail_trap_post.
    now rewrite <- Hpc in Hfragment. }
  pose proof (mti_trap_fragment_R_hart_body h s_body trf Hbody Hmachine
    Hpc Hlegal Hmpv Hgva Hsd Hfragment_pc) as Hrelated.
  destruct (sail_handle_machine_interrupt_from_inner s_body ST.I_M_Timer dest
    s_trap tr Hhandler) as (th & Hhandle).
  assert (Hstate_pc : s_trap = trap_machine_post_state s_body (hart_pc h)).
  { rewrite Hstate. now rewrite <- Hpc. }
  assert (Hfragment_out : sail_run (with_registers reject_effects)
      (trap_machine_write_fragment (hart_pc h)) s_body tt s_trap trf).
  { unfold mti_sail_trap_post in Hfragment_pc.
    now rewrite <- Hstate_pc in Hfragment_pc. }
  unfold mti_sail_trap_post in Hrelated.
  rewrite <- Hstate_pc in Hrelated.
  exists s_trap, tr, trf.
  split; [exact Hhandler|]. split; [exact Hstate_pc|]. split; [exact Hfragment_out|].
  split; [exists th; exact Hhandle|]. exact Hrelated.
Qed.
