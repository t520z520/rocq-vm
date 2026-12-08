(** * Derive exact generated dispatch for every selected interrupt result *)
From Stdlib Require Import ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus SailBoardInputs MacroSchedule ClockBridge HartStateEquiv
  IrqEquivSourceMipBridge IrqEquivTimerProfile IrqEquivSelect IrqEquivUpdateFull IrqEquivPriorityDispatch
  PrivEquiv_MretSretMacro WfiBoundary ScalarAccessSampledNoIrq ScalarAccessUpdateMip
  ScalarAccessNoIrqDispatch ScalarAccessBoardExactPmaBoundary ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem scalar_exact_board_sampled_dispatch ram_size sys h s step_no exit_wait :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let input := sail_board_macro_input ram_size sys step_no exit_wait in
  let updated := sail_mip_before_callback s in
  let sampled := sample_retirement_state updated in
  let selected := select_pending_interrupt (hart_csr h) (hart_priv h)
    (input_hart_irqs input) (input_mtime input) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  exists update_trace dispatch_trace,
    sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt)
      (s, mem) tt (updated, mem) update_trace /\
    sail_run (sail_scalar_physical_effects board)
      (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem)
      (option_map (fun irq =>
        (sail_interrupt_of irq, sail_target_of_source_irq (hart_csr h) (hart_priv h) irq)) selected)
      (sampled, mem) dispatch_trace /\
    R_hart h sampled /\
    (hart_wait h = false ->
      ST.register_lookup SailPostlude.sail_hart_state_reg sampled = ST.HART_ACTIVE tt) /\
    R_scalar_direct_translation_cache (hart_tlb h) sampled /\
    scalar_exact_board_sv39_controls ram_size sampled.
Proof.
  intros board mem input updated sampled selected Hboundary.
  destruct (scalar_exact_board_sampled_fetch_inputs ram_size sys h s step_no exit_wait Hboundary)
    as ((tu & Hupdate) & Hmip & Hmask & Hhart & Hcache & Hcontrol & _ & Hmisa).
  change (ST.register_lookup sail_r_misa sampled = rva20s64_misa) in Hmisa.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa sampled)) ('b"1") = true)
    by (rewrite Hmisa; reflexivity).
  pose proof (scalar_sample_retirement_mip_boundary (hart_csr h)
    (input_hart_irqs input) (input_mtime input) updated Hmip) as Hsampled_mip.
  assert (Hsampled_mask : six_irq_mask (sail_mip_raw sampled)).
  { unfold sampled, sail_mip_raw. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_scalar_dispatch_interrupt_agrees board h sampled mem (input_hart_irqs input)
    (input_mtime input) Hhart HS Hsampled_mip Hsampled_mask) as (td & Hdispatch).
  exists tu, td. split; [exact Hupdate|]. split; [exact Hdispatch|].
  split; [exact Hhart|]. split; [exact (R_hart_active h sampled Hhart)|].
  exact (conj Hcache Hcontrol).
Qed.
