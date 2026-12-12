(** * Cold-reset compressed-zero slot-16 safety from phase premises *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule SailBoardInputs ClockBridge PCBridge BareFetch JumpAlignment HartStateEquiv
  MachineRegisterEquiv SailIrqUpdate IrqEquivTimerProfile IrqEquivUpdateFull TrapEquivEntry
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation PmpAddressPreservation
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessUpdateMipRegisterFrame ScalarAccessExactBoardAlignedPhaseWitnesses
  ScalarAccessExactBoardAlignedRvcSlot16Trace
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessPmpSlot16CertifiedRound ScalarAccessExactBoardCompressedZeroSlot16Trace
  BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import EcallEbreakEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Theorem scalar_exact_board_reset_compressed_zero_certified_illegal_round ram disk sectors :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state irq in
  let i := sail_board_macro_input 0x80000000 sys 0 false in
  ram_half ram (hart_pc h) = (Z_to_bv 16 0) ->
  scalar_pmp_slot16_round_safe 0x80000000 i s mem /\
  exists final trace,
    sail_macro_step handle 0 false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle 0 false s mem false trace
      (HTrap false (exception_code ExcIllegalInstr) (Z_to_bv 64 0)) /\
    sail_pc final = Z_to_bv 64 0 /\
    ST.register_lookup sail_mepc_reg final = hart_pc h /\
    ST.register_lookup sail_mcause_reg final = Z_to_bv 64 (exception_code ExcIllegalInstr) /\
    ST.register_lookup sail_mtval_reg final = Z_to_bv 64 0.
Proof.
  intros sys h s mem irq sampled i Hword.
  assert (Hsize : 4 <= 0x80000000 <= 0x80000000) by lia.
  assert (Hextent : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors Hsize) as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite (scalar_exact_board_boundary_misa _ _ _ _ Hboundary); reflexivity).
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s 0 false Hboundary)
    as ([ti Hupdate] & _ & _ & Hsampled & _ & Hcontrols & _ & Hmisa).
  assert (Hmie : ST.register_lookup r_mie s = sail_zero64).
  { change (ST.register_lookup (ST.R_bitvector_64 ST.mie) s = sail_zero64).
    rewrite (R_mc_mie _ _ (R_hart_machine_csrs _ _ Hhart)). reflexivity. }
  assert (Hsample_mie : ST.register_lookup r_mie sampled = sail_zero64).
  { exact (eq_trans (sail_scalar_sample_after_update_mip_register_frame board s mem irq ti
      r_mie HS eq_refl eq_refl Hupdate) Hmie). }
  destruct (sail_scalar_dispatch_zero_mie_safe_run board ST.Machine sampled mem Hsample_mie)
    as (td & Hdispatch & _).
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
    (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    by exact (R_hart_privilege _ _ Hhart).
  assert (Hpriv_sample : ST.register_lookup sail_priv_reg sampled = ST.Machine)
    by exact (R_hart_privilege _ _ Hsampled).
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt).
  { pose proof (sail_scalar_sample_after_update_mip_register_frame board s mem irq ti
      SailPostlude.sail_hart_state_reg HS eq_refl eq_refl Hupdate) as Hframe.
    rewrite sample_retirement_lookup_other in Hframe by reflexivity.
    exact (eq_trans Hframe (R_hart_active h s Hhart eq_refl)). }
  assert (Htrigger_irq : ST.register_lookup SailPostlude.sail_written_trigger_index_reg irq = None).
  { pose proof (sail_scalar_sample_after_update_mip_register_frame board s mem irq ti
      SailPostlude.sail_written_trigger_index_reg HS eq_refl eq_refl Hupdate) as Hframe.
    rewrite sample_retirement_lookup_other in Hframe by reflexivity.
    exact (eq_trans Hframe (R_hart_no_trigger_index h s Hhart)). }
  assert (Hpc : hart_pc h = sail_pc sampled) by exact (R_hart_pc _ _ Hsampled).
  assert (Halign : Z.rem (bv_unsigned (sail_pc sampled)) 4 = 0)
    by (rewrite <- Hpc; exact scalar_board_reset_pc_aligned).
  assert (Hpaging : scalar_paging_registers (hart_csr h) PrivM sampled).
  { apply (scalar_paging_registers_from_hart h sampled PrivM Hsampled).
    - apply reset_hart_scalar_paging_profile.
    - apply reset_hart_satp_mode_legal. }
  assert (HC : sail_misa_c_enabled sampled).
  { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa sampled) = Z_to_bv 1 1).
    change (ST.register_lookup sail_r_misa sampled = rva20s64_misa) in Hmisa.
    rewrite Hmisa. apply bv_eq. reflexivity. }
  assert (Hcompressed : bv_extract 0 2 (ram_half ram (sail_pc sampled)) <> Z_to_bv 2 3).
  { rewrite <- Hpc, Hword. discriminate. }
  destruct (sail_scalar_exact_board_aligned_bare_rvc_slot16_safe_run 0x80000000 (hart_csr h)
    PrivM sampled (sys_rom sys) ram Hextent (R_hart_pmp _ _ Hsampled)
    ltac:(apply reset_hart_pmp_addresses_legal) Hpriv_sample Hpaging eq_refl Halign HC Hcompressed
    ltac:(rewrite <- Hpc; exact (scalar_board_reset_pc_in_ram 0x80000000 Hsize))
    ltac:(rewrite <- Hpc; reflexivity)
    (scalar_exact_board_sv39_pma _ _ Hcontrols) (scalar_exact_board_sv39_htif _ _ Hcontrols))
    as (tf & Hfetch & Hsafe_fetch).
  rewrite <- Hpc, Hword in Hfetch.
  assert (Hvec : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s)
    (Z_to_bv 64 (exception_code ExcIllegalInstr)) = Some (Z_to_bv 64 0)).
  { change (Sail.tvec_addr (ST.register_lookup (ST.R_bitvector_64 ST.mtvec) s)
      (Z_to_bv 64 (exception_code ExcIllegalInstr)) = Some (Z_to_bv 64 0)).
    rewrite (R_mc_mtvec _ _ (R_hart_machine_csrs _ _ Hhart)).
    reflexivity. }
  rewrite Hpc.
  exact (sail_scalar_certify_exact_board_machine_compressed_zero_round_and_macro_from_phases
    0x80000000 i s irq mem ti td [] tf (Z_to_bv 64 0) eq_refl HS Hupdate Hactive_irq
    Htrigger_irq Hpriv Hmisa Hdispatch Hreenter Hfetch Hsafe_fetch
    (R_hart_no_landing_pad _ _ Hhart) Hvec).
Qed.

Corollary scalar_exact_board_reset_compressed_zero_slot16_safe ram disk sectors :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  ram_half ram (hart_pc scalar_board_reset_hart) = Z_to_bv 16 0 ->
  scalar_pmp_slot16_round_safe 0x80000000
    (sail_board_macro_input 0x80000000 sys 0 false) s mem.
Proof.
  intros sys s mem Hword.
  exact (proj1 (scalar_exact_board_reset_compressed_zero_certified_illegal_round
    ram disk sectors Hword)).
Qed.

Corollary scalar_exact_board_reset_compressed_zero_actual_slot16_safe
    ram disk sectors waiting final final_mem trace :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  ram_half ram (hart_pc scalar_board_reset_hart) = Z_to_bv 16 0 ->
  sail_macro_step handle 0 false (fun _ => true) s mem waiting final final_mem trace ->
  Forall scalar_pmp_slot16_event_safe trace /\ scalar_pmp_slot16_not_tor_locked final.
Proof.
  intros sys s mem Hword Hrun.
  exact (scalar_pmp_slot16_certified_reset_round_preserves_guard
    0x80000000 (sail_board_macro_input 0x80000000 sys 0 false) mem
    waiting final final_mem trace Hrun
    (scalar_exact_board_reset_compressed_zero_slot16_safe ram disk sectors Hword)).
Qed.
