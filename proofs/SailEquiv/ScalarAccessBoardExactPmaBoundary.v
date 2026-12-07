(** * Exact-PMA board boundary and sampled controls *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  MachineRegisterEquiv PmpEquiv FenceEquiv LrScEquiv WfiBoundary
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs MacroSchedule SailIrqUpdate ClockBridge
  IrqEquivTimerProfile IrqEquivUpdateFull IrqEquivSelect PrivEquiv_MretSretMacro BoardMisaPreservation
  ScalarAccessBoardInitialBare ScalarAccessBoardCachePostlude
  ScalarAccessDirectTranslationCache ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaResetFrames
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardControls ScalarAccessBoardTranslationProfile
  ScalarAccessBoardMisaProfile ScalarAccessUpdateMip IrqEquivSourceMipBridge.

Import ListNotations.
Open Scope Z_scope.

Record R_scalar_exact_board_boundary (ram_size : Z) (sys : SysState)
    (h : HartState) (s : ST.regstate) : Prop := {
  scalar_exact_boundary_single_hart : scalar_source_single_hart sys;
  scalar_exact_boundary_hart0 : sys_harts sys !! 0%nat = Some h;
  scalar_exact_boundary_sbuf_empty : hart_sbuf h = [];
  scalar_exact_boundary_hart : R_hart h s;
  scalar_exact_boundary_devices : R_sail_board_devices sys s;
  scalar_exact_boundary_cache : R_scalar_direct_translation_cache (hart_tlb h) s;
  scalar_exact_boundary_controls : scalar_exact_board_sv39_controls ram_size s;
  scalar_exact_boundary_software_mip : scalar_mip_software_frame (hart_csr h) s;
  scalar_exact_boundary_wait : R_wfi_boundary h s;
  scalar_exact_boundary_reservation : R_sail_reservation (hart_reservation h) s;
  scalar_exact_boundary_clock : scalar_board_clock_filters_clear s;
  scalar_exact_boundary_misa : sys_misa_profile sys;
  scalar_exact_boundary_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0
}.

Theorem scalar_exact_board_boundary_from_reset ram_size ram disk sectors :
  4 <= ram_size <= 0x80000000 ->
  R_scalar_exact_board_boundary ram_size (scalar_board_reset_sys ram_size ram disk sectors)
    scalar_board_reset_hart
    (scalar_configure_exact_board_pma ram_size (scalar_board_reset_sail_state ram_size)).
Proof.
  intro Hsize.
  destruct (scalar_exact_board_pma_reset_frames ram_size ram disk sectors Hsize)
    as (Hhart & _ & Hsingle & Hhart0 & Hcache & Hdevices & Hmip & Hwait & Hreserve & Hzero & Hid & _).
  constructor; try assumption.
  - exact (proj1 (proj2 scalar_board_reset_hart_quiescent)).
  - now apply scalar_exact_board_sv39_controls_at_reset.
  - unfold scalar_board_reset_sys. apply reset_system_misa_profile.
Qed.

Lemma scalar_exact_board_boundary_misa sys h s ram_size :
  R_scalar_exact_board_boundary ram_size sys h s ->
  ST.register_lookup sail_r_misa s = rva20s64_misa.
Proof.
  intro Hboundary.
  change (ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa).
  rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _
    (scalar_exact_boundary_hart _ _ _ _ Hboundary))).
  exact (scalar_exact_boundary_misa _ _ _ _ Hboundary _ _
    (scalar_exact_boundary_hart0 _ _ _ _ Hboundary)).
Qed.

Lemma scalar_exact_board_controls_through_irq_sample ram_size s :
  scalar_exact_board_sv39_controls ram_size s ->
  scalar_exact_board_sv39_controls ram_size
    (sample_retirement_state (sail_mip_before_callback s)).
Proof.
  intro Hcontrols. eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
  intros r Hreg. apply scalar_board_controls_through_irq_sample.
  unfold scalar_exact_board_sv39_control_registers in Hreg.
  unfold scalar_board_control_registers. simpl in *. tauto.
Qed.

(** The actual board MIP callback establishes the state used by retirement
    sampling, with the exact PMA and source translation context intact. *)
Theorem scalar_exact_board_sampled_fetch_inputs ram_size sys h s step_no exit_wait :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let input := sail_board_macro_input ram_size sys step_no exit_wait in
  let irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state irq in
  R_scalar_exact_board_boundary ram_size sys h s ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt)
    (s, mem) tt (irq, mem) trace) /\
  source_sail_mip_boundary (hart_csr h) (input_hart_irqs input) (input_mtime input) irq /\
  six_irq_mask (sail_mip_raw irq) /\
  R_hart h sampled /\
  R_scalar_direct_translation_cache (hart_tlb h) sampled /\
  scalar_exact_board_sv39_controls ram_size sampled /\
  scalar_board_clock_filters_clear sampled /\
  ST.register_lookup sail_r_misa sampled = rva20s64_misa.
Proof.
  intros board mem input irq sampled Hboundary.
  pose proof (scalar_exact_board_boundary_misa sys h s ram_size Hboundary) as Hmisa.
  assert (HS : @Operators_mwords.eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
      (MachineWord.N_to_word 1 1) = true).
  { rewrite Hmisa. reflexivity. }
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no exit_wait h s mem
    (scalar_exact_boundary_hart _ _ _ _ Hboundary) HS
    (scalar_exact_boundary_devices _ _ _ _ Hboundary)
    (scalar_exact_boundary_software_mip _ _ _ _ Hboundary))
    as (trace & Hirq & Hirq_related & Hinputs & Hmask).
  split; [now exists trace|]. split; [exact Hinputs|]. split; [exact Hmask|].
  split; [exact (R_hart_sample_retirement h irq Hirq_related)|].
  split.
  { apply (scalar_direct_cache_lookup_frame (hart_tlb h) s);
      [|exact (scalar_exact_boundary_cache _ _ _ _ Hboundary)].
    unfold sampled, irq. rewrite sample_retirement_lookup_other by reflexivity.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  split; [apply scalar_exact_board_controls_through_irq_sample;
    exact (scalar_exact_boundary_controls _ _ _ _ Hboundary)|].
  split; [apply scalar_board_clock_filters_after_sampling;
    exact (scalar_exact_boundary_clock _ _ _ _ Hboundary)|].
  unfold sampled, irq. now rewrite scalar_board_misa_at_retirement_sample.
Qed.
