(** * The first reserved base instruction has a slot-16-safe reset round *)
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
  ScalarAccessExactBoardAlignedPhaseWitnesses ScalarAccessExactBoardPmpCsrObservedPhases
  ScalarAccessPmpcfgFetchRegisterFrame TrapEquivEntry
  ScalarAccessAuipcSlot16Trace ScalarAccessInterruptSlot16Trace ScalarAccessUpdateMipSlot16Trace
  ScalarAccessActiveBaseSlot16Trace ScalarAccessTryStepSlot16Trace ScalarAccessClockSlot16Trace
  ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule SailRunDeterminism
  IrqEquivTrapBoundary ScalarAccessExactBoardRamFetchRegisterFrame
  ScalarAccessBoardExactPmaReservedBaseOpcode ScalarAccessBoardExactPmaResetReservedBase
  ScalarAccessExactBoardReservedBaseSlot16Trace ScalarAccessBoardExactPmaReservedBaseReplay
  ScalarAccessExactBoardResetAlignedBasePhases.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Theorem scalar_exact_board_reset_reserved_base_certified ram disk sectors :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let i := sail_board_macro_input 0x80000000 sys 0 false in
  ram_word32 ram (hart_pc h) = scalar_reserved_base_word ->
  scalar_exact_board_reserved_base_fetch_input i s mem /\
  scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  intros sys h s mem i Hword.
  assert (Hbase : Sail.isRVC (@subrange_vec_dec 32 scalar_reserved_base_word 15 0) = ST.returnM false).
  { reflexivity. }
  destruct (scalar_exact_board_reset_aligned_base_phases ram disk sectors scalar_reserved_base_word Hword Hbase)
    as (ti & td & reentrant & tf & HS & Hupdate & Hpriv & Hactive & Hactive_irq &
      Htrigger_irq & Hdispatch & Hreenter & Hfetch & Hdomain & Help & Hvec).
  set (s_irq := sail_mip_before_callback s) in *.
  set (sampled := sample_retirement_state s_irq) in *.
  assert (Hsample_priv : ST.register_lookup sail_priv_reg sampled = ST.Machine).
  { exact (eq_trans
      (sail_scalar_sample_after_update_mip_preserves_privilege board s mem s_irq ti HS Hupdate)
      Hpriv). }
  assert (Hdispatch_sampled : sail_run handle
      (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) td).
  { rewrite Hsample_priv. exact Hdispatch. }
  assert (Hfetch_domain : scalar_exact_board_ram_fetch_domain 0x80000000 (hart_csr h) s ram).
  { destruct Hdomain as (Hsize_pos & Hpmp & Hlegal & _ & _ & Hpma & Hhtif & Haligned).
    exact (conj Hsize_pos (conj Hpmp (conj Hlegal (conj Hpma (conj Hhtif Haligned))))). }
  assert (Htick : input_tick i = (fun _ => true)) by reflexivity.
  split.
  - unfold scalar_exact_board_reserved_base_fetch_input. cbn zeta.
    try fold s_irq. try fold sampled.
    split; [reflexivity|]. split; [exact Htick|]. split; [exact Hactive|]. split.
    + exists td. exact Hdispatch_sampled.
    + exists sampled, tf. exact Hfetch.
  - exact (sail_scalar_certify_exact_board_reserved_base_machine_round_from_phases
      0x80000000 (hart_csr h) (sys_rom sys) ram i s s_irq sampled mem
      reentrant ti td [] tf (Z_to_bv 64 0) Htick HS Hupdate Hactive_irq Htrigger_irq
      Hpriv Hdispatch Hreenter Hfetch Hfetch_domain Help Hvec).
Qed.
