(** * Derive a slot-16 certificate for the interrupt selected at the exact boundary *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailBoardInputs
  SailRun ClockBridge HartStateEquiv MachineRegisterEquiv WfiBoundary
  IrqEquivSelect IrqEquivPriorityDispatch IrqEquivTimerProfile IrqEquivUpdateFull
  PrivEquiv_MretSretMacro TrapEquivEntry TrapEquivProjection TrapEquivSupervisor
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardInterruptMacro ScalarAccessMachineIrqHart
  ScalarAccessMachineIrqHandler ScalarAccessSupervisorInterruptRun
  ScalarAccessUpdateMip ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardPendingInterruptCertificate ScalarAccessAsyncInterruptSlot16Trace.

Open Scope Z_scope.

Theorem scalar_exact_board_selected_interrupt_ordinary_phases sys h s step_no irq :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cs := hart_csr h in
  let target := sail_target_of_source_irq cs (hart_priv h) irq in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = Some irq ->
  (target = ST.Machine ->
   bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 1) ->
  (target = ST.Supervisor ->
   bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 1) ->
  scalar_exact_board_ordinary_interrupt_round_phases
    (sail_board_macro_input 0x80000000 sys step_no false) s
    (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)).
Proof.
  intros board cs target Hboundary Hawake Hselected Hmachine Hsupervisor.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa; reflexivity).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  set (mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hhart HS (scalar_exact_boundary_devices _ _ _ _ Hboundary)
    (scalar_exact_boundary_software_mip _ _ _ _ Hboundary))
    as (ti & Hupdate & Hirq_rel & Hmip & Hmask).
  set (irq_regs := sail_mip_before_callback s) in *.
  set (sampled := sample_retirement_state irq_regs).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa irq_regs)) ('b"1") = true).
  { unfold irq_regs, sail_mip_before_callback.
    now rewrite register_lookup_set_other by reflexivity. }
  destruct (scalar_sail_sampled_interrupt_dispatch board h irq_regs mem
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) irq
    Hirq_rel HS_irq Hmip Hmask Hselected) as (td & Hdispatch).
  pose proof (R_hart_sample_retirement h irq_regs Hirq_rel) as Hsample.
  change (R_hart h sampled) in Hsample.
  fold sampled in Hdispatch.
  rewrite (R_hart_privilege _ _ Hsample) in Hdispatch.
  assert (Htarget : target = ST.Machine \/ target = ST.Supervisor).
  { unfold target, sail_target_of_source_irq. destruct (hart_priv h); [| |now left];
      destruct (bv_bit (csr_mideleg cs) (Z.to_N (interrupt_code irq)));
      [now right | now left | now right | now left]. }
  assert (Hvector : exists dest,
    (target = ST.Machine /\
      Sail.tvec_addr (ST.register_lookup sail_mtvec_reg sampled)
        (generated_machine_irq_cause (sail_interrupt_of irq) sampled) = Some dest) \/
    (target = ST.Supervisor /\ hart_priv h <> PrivM /\
      Sail.tvec_addr (ST.register_lookup sail_stvec_reg sampled)
        (supervisor_interrupt_cause (sail_interrupt_of irq)) = Some dest)).
  { destruct Htarget as [HM|HSp].
    - exists (trap_vector_pc (csr_mtvec cs) true (interrupt_code irq)).
      left. split; [exact HM|].
      assert (Hmtvec : ST.register_lookup sail_mtvec_reg sampled = csr_mtvec cs).
      { exact (R_mc_mtvec _ _ (R_hart_machine_csrs _ _ Hsample)). }
      rewrite Hmtvec.
      exact (generated_machine_irq_vector_agrees irq sampled (csr_mtvec cs) (Hmachine HM)).
    - exists (trap_vector_pc (csr_stvec cs) true (interrupt_code irq)).
      right. split; [exact HSp|].
      assert (Hnotm : hart_priv h <> PrivM).
      { intro Hm. unfold target, sail_target_of_source_irq in HSp. now rewrite Hm in HSp. }
      split; [exact Hnotm|].
      assert (Hstvec : ST.register_lookup sail_stvec_reg sampled = csr_stvec cs).
      { exact (R_sc_stvec _ _ (R_hart_supervisor_csrs _ _ Hsample)). }
      rewrite Hstvec.
      replace (supervisor_interrupt_cause (sail_interrupt_of irq))
        with (generated_machine_irq_cause (sail_interrupt_of irq) sampled).
      + exact (generated_machine_irq_vector_agrees irq sampled (csr_stvec cs) (Hsupervisor HSp)).
      + rewrite generated_machine_irq_cause_agrees. destruct irq; apply bv_eq; vm_compute; reflexivity. }
  destruct Hvector as (dest & Hvector).
  split; [reflexivity|]. split; [reflexivity|].
  exists (hart_priv h), irq_regs, (sail_interrupt_of irq), target, dest, ti, td.
  cbn beta zeta. split; [exact HS|].
  split; [exact (R_hart_active h s Hhart Hawake)|].
  split; [exact (R_hart_no_trigger_index h s Hhart)|].
  split; [exact (R_hart_privilege _ _ Hhart)|].
  split; [exact Hupdate|]. split; [exact Hdispatch|exact Hvector].
Qed.

Corollary scalar_exact_board_selected_interrupt_round_safe sys h s step_no irq :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cs := hart_csr h in
  let target := sail_target_of_source_irq cs (hart_priv h) irq in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = Some irq ->
  (target = ST.Machine ->
   bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 1) ->
  (target = ST.Supervisor ->
   bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 1) ->
  scalar_pmp_slot16_round_safe 0x80000000 (sail_board_macro_input 0x80000000 sys step_no false)
    s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)).
Proof.
  intros board cs target Hboundary Hawake Hselected Hmachine Hsupervisor.
  pose proof (scalar_exact_board_selected_interrupt_ordinary_phases sys h s step_no irq
    Hboundary Hawake Hselected Hmachine Hsupervisor) as Hphases.
  apply scalar_exact_board_ordinary_interrupt_supplies_actual_handler in Hphases.
  destruct Hphases as (_ & Htick & pm & irq_regs & trap_regs & intr & priv & ti & td & th &
    HS & Hactive & Hpriv & Hupdate & Hdispatch & Hhandler & Hactive_final &
    Htrigger_final & Hsafe_handler).
  exact (sail_scalar_certify_pending_interrupt_round_slot16_from_phases 0x80000000
    (sail_board_macro_input 0x80000000 sys step_no false)
    s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) irq_regs trap_regs pm intr priv ti td th
    Htick HS Hactive Hpriv Hupdate Hdispatch Hhandler Hactive_final Htrigger_final Hsafe_handler).
Qed.
