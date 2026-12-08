(** * Exact replay certificates for actual Machine and Supervisor interrupt delivery *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailScalarPhysicalBus
  MacroSchedule ClockBridge PCBridge MachineRegisterEquiv IrqEquivTimerProfile TrapEquivEntry TrapEquivSupervisor
  ScalarAccessMachineIrqHandler ScalarAccessMachineIrqHart ScalarAccessSupervisorInterruptRun
  ScalarAccessMachineAsyncTrapSlot16Trace ScalarAccessSupervisorAsyncTrapSlot16Trace
  ScalarAccessUpdateMipRegisterFrame ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessBoardExactPmaLabelledMmioTraceReplay ScalarAccessExactBoardPendingInterruptLabelledPhase.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_exact_board_ordinary_interrupt_round_phases i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  exists pm s_irq intr priv dest ti td,
    let sampled := sample_retirement_state s_irq in
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true /\
    ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None /\
    ST.register_lookup sail_priv_reg s = sail_privilege_of pm /\
    sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti /\
    sail_run handle (Sail.dispatchInterrupt (sail_privilege_of pm))
      (sampled, mem) (Some (intr, priv)) (sampled, mem) td /\
    ((priv = ST.Machine /\
      Sail.tvec_addr (ST.register_lookup sail_mtvec_reg sampled)
        (generated_machine_irq_cause intr sampled) = Some dest) \/
     (priv = ST.Supervisor /\ pm <> PrivM /\
      Sail.tvec_addr (ST.register_lookup sail_stvec_reg sampled)
        (supervisor_interrupt_cause intr) = Some dest)).

Theorem scalar_exact_board_ordinary_interrupt_supplies_actual_handler i s mem :
  scalar_exact_board_ordinary_interrupt_round_phases i s mem ->
  scalar_exact_board_pending_interrupt_round_phases i s mem.
Proof.
  intros (Hexit & Htick & pm & s_irq & intr & priv & dest & ti & td &
    HS & Hactive & Htrigger & Hpriv & Hupdate & Hdispatch & Htrap).
  set (sampled := sample_retirement_state s_irq) in *.
  assert (Hactive_sampled : ST.register_lookup SailPostlude.sail_hart_state_reg sampled =
      ST.HART_ACTIVE tt).
  { unfold sampled.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_hart_state_reg HS eq_refl eq_refl Hupdate).
    exact Hactive. }
  assert (Htrigger_sampled : ST.register_lookup SailPostlude.sail_written_trigger_index_reg sampled = None).
  { unfold sampled.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_written_trigger_index_reg HS eq_refl eq_refl Hupdate).
    exact Htrigger. }
  assert (Hpriv_sampled : ST.register_lookup sail_priv_reg sampled = sail_privilege_of pm).
  { unfold sampled.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      sail_priv_reg HS eq_refl eq_refl Hupdate).
    exact Hpriv. }
  pose proof (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti HS Hupdate) as HS_sampled.
  split; [exact Hexit|]. split; [exact Htick|].
  destruct Htrap as [(-> & Hvec) | (-> & Hnotm & Hvec)].
  - destruct (sail_scalar_handle_machine_interrupt_slot16_safe_run board mem sampled intr dest Hvec)
      as (th & Hhandler & Hsafe).
    eexists pm, s_irq, _, intr, ST.Machine, ti, td, th.
    cbn beta zeta. repeat split; try eassumption.
    + unfold put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
      rewrite machine_irq_post_state_frame by discriminate. exact Hactive_sampled.
    + unfold put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
      rewrite machine_irq_post_state_frame by discriminate. exact Htrigger_sampled.
  - destruct (sail_scalar_handle_supervisor_interrupt_slot16_safe_run board mem sampled pm intr dest
      Hnotm Hpriv_sampled HS_sampled Hvec) as (th & Hhandler & Hsafe).
    eexists pm, s_irq, _, intr, ST.Supervisor, ti, td, th.
    cbn beta zeta. repeat split; try eassumption.
    + unfold put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
      rewrite supervisor_interrupt_store_state_frame by discriminate. exact Hactive_sampled.
    + unfold put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
      rewrite supervisor_interrupt_store_state_frame by discriminate. exact Htrigger_sampled.
Qed.

Theorem scalar_exact_board_ordinary_interrupt_phases_supply_certificate
    `{FloatOps} (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z) i s mem :
  scalar_exact_board_ordinary_interrupt_round_phases i s mem ->
  scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors i s mem /\
  scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  intro Hactual.
  apply scalar_exact_board_pending_interrupt_phases_supply_certificate.
  now apply scalar_exact_board_ordinary_interrupt_supplies_actual_handler.
Qed.
