(** * Actual scheduler phases for a non-compressed instruction at exact reset *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule SailBoardInputs BareFetch PCBridge ClockBridge
  HartStateEquiv MachineRegisterEquiv XRegBridge TryStepSuccess ActiveOpImm SailIrqUpdate IrqEquivUpdateFull IrqEquivTimerProfile PrivEquiv_MretSret
  DecodeEquiv_Upper ExecEquiv_Upper ScalarAccessActiveLoad ScalarAccessPaging ICacheBoundary
  ScalarPagingProfilePreservation SatpModePreservation PmpAddressPreservation
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaUpperSchedule
  ScalarAccessBoardMachinePmmLegalize
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessPmaRangeComposition ScalarAccessRetiredMacro
  ScalarAccessExactBoardBareFetchSlot16Trace ScalarAccessUpdateMipRegisterFrame
  ScalarAccessExactBoardQuiescentCanonicalBasePhases ScalarAccessExactBoardPmpCsrObservedPhases
  ScalarAccessPmpcfgFetchRegisterFrame TrapEquivEntry
  ScalarAccessAuipcSlot16Trace ScalarAccessInterruptSlot16Trace ScalarAccessUpdateMipSlot16Trace
  ScalarAccessActiveBaseSlot16Trace ScalarAccessTryStepSlot16Trace ScalarAccessClockSlot16Trace
  ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule SailRunDeterminism
  IrqEquivTrapBoundary ScalarAccessExactBoardRamFetchRegisterFrame
  ScalarAccessBoardExactPmaReservedBaseOpcode.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Theorem scalar_exact_board_reset_aligned_base_phases ram disk sectors raw :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state irq in
  ram_word32 ram (hart_pc h) = raw ->
  Sail.isRVC (@subrange_vec_dec 32 raw 15 0) = ST.returnM false ->
  exists ti td reentrant tf,
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true /\
    sail_run handle (Sail.update_mip tt) (s, mem) tt (irq, mem) ti /\
    ST.register_lookup sail_priv_reg s = ST.Machine /\
    ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
    ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt /\
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg irq = None /\
    sail_run handle (Sail.dispatchInterrupt ST.Machine) (sampled, mem) None (sampled, mem) td /\
    sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
      (sampled, mem) reentrant (sampled, mem) [] /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (sampled, mem) tf /\
    scalar_exact_board_bare_ram_fetch_domain 0x80000000 (hart_csr h) PrivM s ram /\
    ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") /\
    Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s)
      (Z_to_bv 64 (exception_code ExcIllegalInstr)) = Some (Z_to_bv 64 0).
Proof.
  intros sys h s mem irq sampled Hword Hbase.
  assert (Hsize : 4 <= 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors Hsize) as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hpc : hart_pc h = sail_pc s) by exact (R_hart_pc _ _ Hhart).
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite (scalar_exact_board_boundary_misa _ _ _ _ Hboundary); reflexivity).
  assert (Hmie : ST.register_lookup r_mie s = sail_zero64).
  { change (ST.register_lookup (ST.R_bitvector_64 ST.mie) s = sail_zero64).
    rewrite (R_mc_mie _ _ (R_hart_machine_csrs _ _ Hhart)). reflexivity. }
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    by exact (R_hart_privilege _ _ Hhart).
  pose proof (R_hart_active h s Hhart eq_refl) as Hactive.
  pose proof (R_hart_no_trigger_index h s Hhart) as Htrigger.
  assert (Halign : Z.rem (bv_unsigned (sail_pc s)) 4 = 0)
    by (rewrite <- Hpc; exact scalar_board_reset_pc_aligned).
  assert (Hdomain : scalar_exact_board_bare_ram_fetch_domain 0x80000000 (hart_csr h) PrivM s ram).
  { unfold scalar_exact_board_bare_ram_fetch_domain. cbv beta zeta.
    split; [lia|]. split; [exact (R_hart_pmp _ _ Hhart)|].
    split; [apply reset_hart_pmp_addresses_legal|].
    split.
    { apply (scalar_paging_registers_from_hart h s PrivM Hhart).
      - apply reset_hart_scalar_paging_profile.
      - apply reset_hart_satp_mode_legal. }
    split; [reflexivity|].
    pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hcontrols.
    split; [exact (scalar_exact_board_sv39_pma _ _ Hcontrols)|].
    split; [exact (scalar_exact_board_sv39_htif _ _ Hcontrols)|].
    left. rewrite <- Hpc. split; [exact scalar_board_reset_pc_aligned|].
    split; [rewrite Hword; exact Hbase|].
    split; [exact (scalar_board_reset_pc_in_ram 0x80000000 Hsize)|reflexivity]. }
  destruct (scalar_exact_board_quiescent_canonical_aligned_base_phases (hart_csr h) PrivM s
    (sys_rom sys) ram raw HS Hpriv Hmie Halign
    ltac:(rewrite <- Hpc; exact Hword) Hdomain)
    as (ti & td & reentrant & tf & Hupdate & Hdispatch & Hreenter & Hfetch).
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt).
  { pose proof (sail_scalar_sample_after_update_mip_register_frame board s mem irq ti
      SailPostlude.sail_hart_state_reg HS eq_refl eq_refl Hupdate) as Hframe.
    rewrite sample_retirement_lookup_other in Hframe by reflexivity.
    exact (eq_trans Hframe Hactive). }
  assert (Htrigger_irq : ST.register_lookup SailPostlude.sail_written_trigger_index_reg irq = None).
  { pose proof (sail_scalar_sample_after_update_mip_register_frame board s mem irq ti
      SailPostlude.sail_written_trigger_index_reg HS eq_refl eq_refl Hupdate) as Hframe.
    rewrite sample_retirement_lookup_other in Hframe by reflexivity.
    exact (eq_trans Hframe Htrigger). }
  assert (Hvec : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s)
    (Z_to_bv 64 (exception_code ExcIllegalInstr)) = Some (Z_to_bv 64 0)).
  { change (Sail.tvec_addr (ST.register_lookup (ST.R_bitvector_64 ST.mtvec) s)
      (Z_to_bv 64 (exception_code ExcIllegalInstr)) = Some (Z_to_bv 64 0)).
    rewrite (R_mc_mtvec _ _ (R_hart_machine_csrs _ _ Hhart)).
    reflexivity. }
  exists ti, td, reentrant, tf.
  split; [exact HS|].
  split; [exact Hupdate|].
  split; [exact Hpriv|].
  split; [exact Hactive|].
  split; [exact Hactive_irq|].
  split; [exact Htrigger_irq|].
  exact (conj Hdispatch (conj Hreenter (conj Hfetch (conj Hdomain
    (conj (R_hart_no_landing_pad _ _ Hhart) Hvec))))).
Qed.
