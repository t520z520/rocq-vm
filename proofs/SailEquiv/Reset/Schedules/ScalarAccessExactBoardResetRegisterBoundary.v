(** The exact-board endpoint of a cold-reset register write with a reflected source schedule. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro ClockBridge XRegBridge PCBridge TryStepSuccess
  IrqEquivUpdateFull PrivEquiv_MretSretMacro BoundaryOutcomeAgreement
  SailScalarPhysicalBus SailPhysicalBus ScalarAccessFetchDataFrame BareFetch
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaBoundary ScalarAccessDirectTranslationCache
  ScalarAccessCounterGates ScalarAccessBoardSoftwareMip
  ScalarAccessBoardCachePostlude ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPmaLoadBoardFinishScheduleLength
  ScalarAccessExactBoardResetRegisterRetireRHart.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_register_final_boundary `{FloatOps}
    ram disk sectors (rd : reg_id) (value : word64) (length : Z) fetched trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) length) in
  let final := tick_clock_state (successful_try_step_state
    (sail_xwrite entry rd value)) in
  let hread := set_icache (set_tlb h (hart_tlb h)) fetched in
  let retire := retire_to (write_xreg hread rd value)
    (bv_add_Z (hart_pc h) length) in
  let sys_final := scalar_source_board_tick
    (scalar_source_board retire sys (sys_ram sys)) in
  clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys_final ->
  sail_macro_step (sail_scalar_physical_effects board) 0 false
      (fun _ => true) s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
      false final (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) trace ->
  sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) 0
      false s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) false trace HRetired ->
    R_scalar_exact_board_boundary 0x80000000 sys_final retire final /\
    scalar_board_clocked_macro_execution board 0 sys h s sys_final retire final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board sys h s s_irq sampled entry final hread retire sys_final Hschedule Hrun Hobserved.
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors
    ltac:(lia)) as Hboundary.
  cbv zeta in Hboundary.
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s 0 false Hboundary)
    as (_ & Hirq_boundary & Hmask & _ & Hsample_cache & _ & _ & _).
  pose proof (scalar_software_mip_frame_of_boundary _ _ _ _ Hirq_boundary Hmask) as Hmip.
  assert (Hwait : hart_wait h = false) by exact (proj1 scalar_board_reset_hart_quiescent).
  assert (Hframe : scalar_fetch_data_reg_frame sampled entry).
  { unfold sampled, s_irq, entry. apply scalar_fetch_data_reg_frame_nextpc. }
  assert (Hentry_cache : R_scalar_direct_translation_cache (hart_tlb h) entry).
  { apply (scalar_direct_cache_lookup_frame (hart_tlb h) sampled); [|exact Hsample_cache].
    unfold entry, put_sail_nextpc.
    apply register_lookup_set_other. reflexivity. }
  pose proof (scalar_ram_load_clock_preserves_direct_cache (hart_tlb h) entry rd
    value Hentry_cache) as Hcache.
  pose proof (scalar_exact_board_reset_register_retirement_rhart
    ram disk sectors fetched rd value length) as Hrelated.
  cbv zeta in Hrelated.
  destruct (scalar_exact_board_load_finish_from_reflected_schedule_at_length
    sys h s 0 length entry rd value (hart_tlb h) fetched final trace
    Hboundary Hwait Hmip Hframe Hschedule Hrelated Hcache eq_refl Hrun)
    as (Hclock & Hnext & Hcontrols).
  exact (conj Hnext (conj Hclock Hcontrols)).
Qed.
