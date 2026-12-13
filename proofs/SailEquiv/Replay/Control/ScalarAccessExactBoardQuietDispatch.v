(** * Derive actual Sail quiet dispatch at a clocked active boundary *)
From Stdlib Require Import ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus SailBoardInputs MacroSchedule ClockBridge HartStateEquiv IrqEquivTimerProfile
  IrqEquivUpdateFull PrivEquiv_MretSretMacro WfiBoundary
  ScalarAccessSampledNoIrq ScalarAccessUpdateMip ScalarAccessBoardExactPmaBoundary
  ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude
  ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem scalar_exact_board_quiet_dispatch ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let input := sail_board_macro_input ram_size sys step_no false in
  let irq_regs := sail_mip_before_callback s in
  let sampled := sample_retirement_state irq_regs in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (input_mtime input) = None ->
  exists update_trace dispatch_trace,
    sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt)
      (s, mem) tt (irq_regs, mem) update_trace /\
    sail_run (sail_scalar_physical_effects board)
      (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) dispatch_trace /\
    R_hart h sampled /\
    ST.register_lookup SailPostlude.sail_hart_state_reg sampled = ST.HART_ACTIVE tt /\
    R_scalar_direct_translation_cache (hart_tlb h) sampled /\
    scalar_exact_board_sv39_controls ram_size sampled.
Proof.
  intros board mem input irq_regs sampled Hboundary Hawake Hnone.
  pose proof (scalar_exact_board_boundary_misa sys h s ram_size Hboundary) as Hmisa.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa; reflexivity).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hhart HS (scalar_exact_boundary_devices _ _ _ _ Hboundary)
    (scalar_exact_boundary_software_mip _ _ _ _ Hboundary))
    as (ti & Hupdate & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa irq_regs)) ('b"1") = true).
  { unfold irq_regs, sail_mip_before_callback.
    now rewrite register_lookup_set_other by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h irq_regs mem
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) Hirq_rel HS_irq Hmip Hmask Hnone)
    as (td & Hdispatch).
  pose proof (R_hart_sample_retirement h irq_regs Hirq_rel) as Hsample.
  exists ti, td. split; [exact Hupdate|]. split; [exact Hdispatch|].
  split; [exact Hsample|].
  split; [exact (R_hart_active h sampled Hsample Hawake)|].
  split.
  - apply (scalar_direct_cache_lookup_frame (hart_tlb h) s);
      [|exact (scalar_exact_boundary_cache _ _ _ _ Hboundary)].
    unfold sampled, irq_regs. rewrite sample_retirement_lookup_other by reflexivity.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup.
  - apply scalar_exact_board_controls_through_irq_sample.
    exact (scalar_exact_boundary_controls _ _ _ _ Hboundary).
Qed.
