(** * Shared illegal-instruction label for a scheduled Supervisor WFI exit *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro MacroSchedule
  ClockBridge BoundaryOutcomeAgreement SeqMacroOutcome SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs HartStateEquiv MachineRegisterEquiv WfiBoundary SailIrqUpdate
  IrqEquivTimerProfile IrqEquivUpdateFull TrapEquivEntry TrapEquivSupervisor WfiEquivWake
  ScalarAccessBoardExactPmaBoundary ScalarAccessUpdateMip ScalarAccessPmaRangeComposition
  ScalarAccessWfiWakeDecision ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessOrdinaryTrapHandler ScalarAccessWfiForcedTrapObserved ScalarAccessBoardWfiExitInput.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem scalar_exact_board_scheduled_wfi_trap_label_agrees `{FloatOps} sys h s step_no dest :
  let board := sail_rva20s64_board_config 0x80000000 in
  let i := sail_board_macro_input 0x80000000 sys step_no true in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let effects := sail_scalar_physical_effects board in
  let cause := exception_code ExcIllegalInstr in
  let tval := Z_to_bv 64 0x10500073 in
  let vector :=
    if bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s) (Z.to_N cause)
    then ST.register_lookup sail_stvec_reg s else ST.register_lookup sail_mtvec_reg s in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = true ->
  hart_priv h = PrivS ->
  bv_bit (csr_mstatus (hart_csr h)) mstatus_TW_bit = true ->
  pending_interrupts (hart_csr h) (derive_irqs board sys 0) (input_mtime i) = Z_to_bv 64 0 ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None ->
  Sail.tvec_addr vector (Z_to_bv 64 cause) = Some dest ->
  hart_labeled_boundary_action translate_addr_direct (board_to_platform_cfg board 0)
    (input_hart_irqs i) (input_mtime i) h (HTrap false cause tval) HInternal
    (apply_trap h false cause tval) /\
  (exists final trace,
    sail_macro_step effects step_no true (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome effects step_no true s mem false trace (HTrap false cause tval)) /\
  scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  intros board i mem effects cause tval vector Hboundary Hwait Hpriv Htw Hidle Htrigger Hvector.
  split.
  { exact (scalar_board_forced_wfi_exit_labelled 0x80000000 sys step_no h Hwait Hpriv Htw Hidle). }
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  destruct (scalar_exact_boundary_wait _ _ _ _ Hboundary Hwait)
    as (info & Hwaiting & Hraw & _).
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite (scalar_exact_board_boundary_misa _ _ _ _ Hboundary); reflexivity).
  assert (Hpriv_sail : ST.register_lookup sail_priv_reg s = ST.Supervisor).
  { pose proof (R_hart_privilege _ _ Hhart) as Hprivilege.
    unfold R_privilege in Hprivilege. rewrite Hpriv in Hprivilege. exact Hprivilege. }
  assert (HTW : @eq_vec 1 (Sail._get_Mstatus_TW (ST.register_lookup sail_mstatus_reg_wake s)) ('b"1") = true).
  { unfold sail_mstatus_reg_wake.
    exact (eq_trans (sail_mstatus_TW_agrees _ _ (R_hart_machine_csrs _ _ Hhart)) Htw). }
  set (s_irq := sail_mip_before_callback s).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no true h s mem
    Hhart HS (scalar_exact_boundary_devices _ _ _ _ Hboundary)
    (scalar_exact_boundary_software_mip _ _ _ _ Hboundary))
    as (ti & Hupdate & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. exact HS. }
  destruct (sail_wfi_sampled_should_wake_matches_pending reject_effects h s_irq
    (input_hart_irqs i) (input_mtime i) Hirq_rel HS_irq Hmip Hmask) as (tw & Hwake).
  assert (Hidle_scheduled :
    pending_interrupts (hart_csr h) (input_hart_irqs i) (input_mtime i) = Z_to_bv 64 0)
    by exact Hidle.
  rewrite bool_decide_false in Hwake by congruence.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hwake) as Hwake_physical.
  destruct (sail_scalar_wfi_forced_supervisor_trap_observed_certified 0x80000000
    i s mem s_irq info ti tw dest eq_refl eq_refl HS Hwaiting Hpriv_sail HTW Htrigger
    Hvector Hupdate Hwake_physical) as ((final & trace & Hrun & _ & Hlabel) & Hsafe).
  split; [|exact Hsafe]. exists final, trace. split; [exact Hrun|].
  rewrite Hraw, scalar_illegal_instr_exception_context,
    (scalar_address_exception_outcome ExcIllegalInstr _ _ ScalarIllegalInstr) in Hlabel.
  exact Hlabel.
Qed.
