(** * Slot 16 event safety for generated Machine interrupt delivery *)
From Stdlib Require Import List ZArith Strings.String.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun TrapEquivEntry
  TrapEquivRegisters TrapEquivMtiRun IrqEquivTrapBoundary SailIrqUpdate PCBridge
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  ScalarAccessMachineIrqHandler ScalarAccessMachineIrqHart
  ScalarAccessPmpSlot16Trace ScalarAccessTryStepSlot16Trace ScalarAccessMachineSyncTrapSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.

Local Lemma scalar_machine_interrupt_write_slot16_safe_run intr s pc :
  exists trace, sail_run (with_registers reject_effects)
    (gen_machine_irq_write_block intr pc) s tt (machine_irq_post_state intr s pc) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  rewrite gen_machine_irq_write_block_eq.
  eexists. split.
  - unfold machine_irq_write_fragment, machine_irq_post_state.
    repeat frag_step.
    all: try (repeat (try (rewrite register_lookup_set_other by reflexivity);
                        try (rewrite register_lookup_set_same))).
    all: constructor.
  - repeat constructor.
Qed.

Local Lemma scalar_machine_track_interrupt_slot16_safe_run s cause :
  exists trace, sail_run (with_registers reject_effects)
    (Sail.track_trap ST.Machine true cause) s tt s trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  assert (Hstatus : Sail.csr_name_map_backwards "mstatus"%string = ST.returnM (Z_to_bv 12 0x300))
    by (vm_compute; reflexivity).
  assert (Hstatus_hi : Sail.csr_name_map_backwards "mstatush"%string = ST.returnM (Z_to_bv 12 0x310))
    by (vm_compute; reflexivity).
  assert (Hcause : Sail.csr_name_map_backwards "mcause"%string = ST.returnM (Z_to_bv 12 0x342))
    by (vm_compute; reflexivity).
  assert (Htval : Sail.csr_name_map_backwards "mtval"%string = ST.returnM (Z_to_bv 12 0x343))
    by (vm_compute; reflexivity).
  assert (Hepc : Sail.csr_name_map_backwards "mepc"%string = ST.returnM (Z_to_bv 12 0x341))
    by (vm_compute; reflexivity).
  assert (Hsd : Sail.currentlyEnabled ST.Ext_Ssdbltrp = ST.returnM false) by (vm_compute; reflexivity).
  eexists. split.
  - unfold Sail.track_trap, Sail.read_mstatus.
    rewrite Hstatus, Hstatus_hi, Hcause, Htval, Hepc, Hsd, SailIrqUpdate.H_false.
    cbn [Sail.long_csr_write_callback Sail.csr_write_callback Sail.trap_callback ST.Defs.bind0].
    repeat frag_step. constructor.
  - repeat constructor.
Qed.

Theorem sail_machine_interrupt_inner_slot16_safe_run intr s pc dest :
  Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s) (generated_machine_irq_cause intr s) = Some dest ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Machine (ST.Interrupt intr) pc)
    s dest (machine_irq_post_state intr s pc) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intro Hvec. rewrite trap_handler_machine_irq_eq.
  set (post := machine_irq_post_state intr s pc).
  assert (Hcause_post : ST.register_lookup mcause_mti_reg post = generated_machine_irq_cause intr s).
  { unfold post. apply machine_irq_post_state_mcause. }
  assert (Hvec_post : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg post)
      (generated_machine_irq_cause intr s) = Some dest).
  { unfold post. rewrite machine_irq_post_state_frame by discriminate. exact Hvec. }
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects s priv_reg)
    as (t_priv & Hpriv & Hsafe_priv).
  destruct (scalar_machine_interrupt_write_slot16_safe_run intr s pc)
    as (t_write & Hwrite & Hsafe_write).
  destruct (scalar_machine_track_interrupt_slot16_safe_run post (Sail.trapCause_bits (ST.Interrupt intr)))
    as (t_track & Htrack & Hsafe_track).
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects post mcause_mti_reg)
    as (t_cause & Hcause & Hsafe_cause).
  rewrite Hcause_post in Hcause.
  destruct (ScalarAccessMachineSyncTrapSlot16Trace.scalar_machine_trap_vector_slot16_safe_run
    post _ dest Hvec_post) as (t_vec & Hvector & Hsafe_vec).
  exists (t_priv ++ [] ++ t_write ++ [] ++ [] ++ t_track ++ t_cause ++ t_vec ++ [] ++ []).
  split.
  - unfold gen_machine_irq_core.
    eapply sail_run_bind with (tr1 := t_priv); [exact Hpriv|].
    cbn beta iota. eapply sail_run_bind with (tr1 := []);
      [rewrite mit_disabled; constructor|].
    cbn beta iota. eapply sail_run_bind with (tr1 := t_write); [exact Hwrite|].
    cbn beta iota. eapply sail_run_bind with (tr1 := []);
      [rewrite ce_sdtrig; constructor|].
    cbn beta iota. eapply sail_run_bind with (tr1 := []); [constructor|].
    cbn beta iota. eapply sail_run_bind with (tr1 := t_track); [exact Htrack|].
    cbn beta iota. eapply sail_run_bind with (tr1 := t_cause); [exact Hcause|].
    cbn beta iota. eapply sail_run_bind with (tr1 := t_vec); [exact Hvector|].
    cbn beta iota. eapply sail_run_bind with (tr1 := []);
      [rewrite itrigger_disabled; constructor|].
    constructor.
  - cbn [app]. rewrite !app_nil_r.
    repeat (apply Forall_app; split); assumption.
Qed.

Theorem sail_scalar_handle_machine_interrupt_slot16_safe_run board mem s intr dest :
  Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s) (generated_machine_irq_cause intr s) = Some dest ->
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.handle_interrupt intr ST.Machine) (s, mem) tt
    (put_sail_nextpc (machine_irq_post_state intr s (sail_pc s)) dest, mem) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intro Hvec.
  destruct (sail_machine_interrupt_inner_slot16_safe_run intr s (sail_pc s) dest Hvec)
    as (t_inner & Hinner & Hsafe_inner).
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects s sail_pc_reg)
    as (t_pc & Hpc & Hsafe_pc).
  assert (Hlocal : exists trace, sail_run (with_registers reject_effects)
    (Sail.handle_interrupt intr ST.Machine) s tt
    (put_sail_nextpc (machine_irq_post_state intr s (sail_pc s)) dest) trace /\
    Forall scalar_pmp_slot16_event_safe trace).
  { unfold Sail.handle_interrupt. eexists. split.
    - eapply sail_run_bind; [exact Hpc|].
      eapply sail_run_bind.
      + exact (sail_machine_trap_handler_from_inner s (ST.Interrupt intr) (sail_pc s) dest _ _ Hinner).
      + econstructor; [reflexivity|constructor].
    - apply Forall_app. split; [exact Hsafe_pc|].
      apply Forall_app. split; [exact Hsafe_inner|].
      repeat constructor. }
  destruct Hlocal as (trace & Hlocal & Hsafe).
  exists trace. split; [|exact Hsafe].
  exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hlocal).
Qed.
