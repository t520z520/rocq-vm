(** Generated 32-bit ECALL/EBREAK rounds with an independently supplied
    routed source trap.  The reachable profile supplies the privileged-state
    and vector guards; the aperture replacement joins the source endpoint to
    the generated typed round before the separate Sail macro is matched. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast Hart CSR Decode FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardEcallTypedRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardEbreakTypedRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardSoftwareTrapApertureTypedRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardRamOutcomeActualRun.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaActualBaseFetchMatchLean.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaReachableDataProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import RamWriteAdapter.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import EcallEbreakEquiv_ActiveMacro.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRoutedEbreakClassifier.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSourceFetchTotal.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
Import ListNotations.
Open Scope Z_scope.

Section GeneratedSoftwareTrapApertureRound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_ebreak_generated_aperture_round
    (i : macro_input) (sys sysbody : SysState)
    (h source_end : HartState) (s : ST.regstate)
    (event_txns : list BusTxn) (fetched : ST.regstate) (tf : list SailEvent)
    (waiting : bool) (final : ST.regstate) (final_mem : SailPhysicalMemory)
    (trace : list SailEvent) :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h
    (HTrap false 3 (hart_pc h), HBus event_txns) source_end ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) event_txns ->
  bus_txns_step route event_txns sys sysbody ->
  sail_run handle (Sail.fetch tt)
    (sample_retirement_state (sail_mip_before_callback s), memory sys)
    (ST.F_Base (sync_instruction_word MachineEbreak)) (fetched, memory sys) tf ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (memory sys) waiting final final_mem trace ->
  exists sys' obs,
    waiting = false /\
    final_mem = memory sys' /\
    obs = mkHartMacroObservation (HTrap false 3 (hart_pc h)) event_txns /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s waiting
      sys' source_end final trace obs.
Proof.
  intros Hinv Hwait Hnone Hstep Hrequests Hroute Hfetch Hexit Hticks Hrun.
  destruct Hinv as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile
      initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & Hepc & Hsd & Hmodes & Hvec & _).
  destruct (scalar_exact_board_actual_base_fetch_match_lean
      sys h s (sync_instruction_word MachineEbreak) fetched tf
      Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hfetch)
    as (txns & tlb & ic & Hmatch & Hsuccess & Hic).
  assert (Hdecode : decode32 (sync_instruction_word MachineEbreak) = Some I_EBreak)
    by reflexivity.
  rewrite Hdecode in Hmatch.
  assert (Hmachine :
      (let delegated := (negb (bool_decide (hart_priv h = PrivM)) &&
        bv_bit (csr_medeleg (hart_csr h)) 3)%bool in
       delegated = false -> bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
         bv_bit (csr_mstatus (hart_csr h)) 38 = false)).
  { cbn beta zeta. intros _. exact Hmodes. }
  assert (Hvector :
      (let delegated := (negb (bool_decide (hart_priv h = PrivM)) &&
        bv_bit (csr_medeleg (hart_csr h)) 3)%bool in
       let vec := if delegated then csr_stvec (hart_csr h) else csr_mtvec (hart_csr h) in
       bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)).
  { exact (Hvec 3). }
  pose proof (scalar_exact_board_ebreak_typed_ram_round
      initial_ram disk sectors sys h s (input_step_no i) txns tlb ic fetched tf
      (conj Hreach (conj Hcoherent Hboundary)) Hwait Hnone Hepc Hsd
      Hmachine Hvector Hmatch Hsuccess)
    as (sys1 & h1 & s1 & trace1 & canonical & Hendpoint & Hsysdef & Hobservation
        & Hround & Hcandidate).
  change (h1 = apply_trap (set_icache (set_tlb h tlb) ic) false 3 (hart_pc h))
    in Hendpoint.
  assert (Hround' : scalar_exact_board_ram_outcome_round initial_ram disk sectors
      (ScalarAccessExactBoardEbreakTypedRound.ebreak_input sys (input_step_no i))
      sys h s false sys1 h1 s1 trace1 canonical) by exact Hround.
  assert (Hcanonical_outcome :
      macro_boundary_outcome canonical = HTrap false 3 (hart_pc h)).
  { rewrite Hobservation. reflexivity. }
  destruct (scalar_exact_board_ebreak_routed_aperture_round_replace_source
      initial_ram disk sectors
      (ScalarAccessExactBoardEbreakTypedRound.ebreak_input sys (input_step_no i))
      sys sysbody sys1 h h1 source_end s s1 false trace1 canonical
      event_txns txns 4 (sync_instruction_word MachineEbreak) tlb ic
      Hround' Hcanonical_outcome Hendpoint eq_refl
      (fun pa Hallow =>
        proj1 (scalar_sail_board_fetch_pma_allows_iff_range
          0x80000000 0 pa W2 ltac:(lia)) Hallow)
      Hcoherent (proj1 Hmatch) (proj1 (proj2 Hmatch)) Hdecode
      (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary)
      Hstep Hrequests Hroute
      ltac:(rewrite Hsysdef; reflexivity))
    as (actual & Hactual_obs & -> & _ & Hactual_round).
  destruct (scalar_exact_board_ram_outcome_match_actual_run
      initial_ram disk sectors
      (ScalarAccessExactBoardEbreakTypedRound.ebreak_input sys (input_step_no i)) i
      sys h s false sys1 source_end s1 trace1 actual
      waiting final final_mem trace
      eq_refl (eq_sym Hexit) (eq_sym (Hticks false))
      Hactual_round Hcandidate Hrun)
    as (Hwaiting & _ & Hmem & _ & Hmatched).
  exists sys1, actual. exact (conj Hwaiting (conj Hmem (conj Hactual_obs Hmatched))).
Qed.

Theorem scalar_exact_board_ecall_generated_aperture_round
    (i : macro_input) (sys sysbody : SysState)
    (h source_end : HartState) (s : ST.regstate)
    (event_txns : list BusTxn) (fetched : ST.regstate) (tf : list SailEvent)
    (waiting : bool) (final : ST.regstate) (final_mem : SailPhysicalMemory)
    (trace : list SailEvent) :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  let cause := exception_code (scalar_source_ecall_exception h) in
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h
    (HTrap false cause (Z_to_bv 64 0), HBus event_txns) source_end ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) event_txns ->
  bus_txns_step route event_txns sys sysbody ->
  sail_run handle (Sail.fetch tt)
    (sample_retirement_state (sail_mip_before_callback s), memory sys)
    (ST.F_Base (sync_instruction_word MachineEcall)) (fetched, memory sys) tf ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (memory sys) waiting final final_mem trace ->
  exists sys' obs,
    waiting = false /\
    final_mem = memory sys' /\
    obs = mkHartMacroObservation (HTrap false cause (Z_to_bv 64 0)) event_txns /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s waiting
      sys' source_end final trace obs.
Proof.
  intros Hinv Hwait Hnone cause Hstep Hrequests Hroute Hfetch Hexit Hticks Hrun.
  destruct Hinv as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile
      initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & Hepc & Hsd & Hmodes & Hvec & _).
  destruct (scalar_exact_board_actual_base_fetch_match_lean
      sys h s (sync_instruction_word MachineEcall) fetched tf
      Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hfetch)
    as (txns & tlb & ic & Hmatch & Hsuccess & Hic).
  assert (Hdecode : decode32 (sync_instruction_word MachineEcall) = Some I_ECall)
    by reflexivity.
  rewrite Hdecode in Hmatch.
  assert (Hmachine :
      (let delegated := (negb (bool_decide (hart_priv h = PrivM)) &&
        bv_bit (csr_medeleg (hart_csr h)) (Z.to_N cause))%bool in
       delegated = false -> bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
         bv_bit (csr_mstatus (hart_csr h)) 38 = false)).
  { cbn beta zeta. intros _. exact Hmodes. }
  assert (Hvector :
      (let delegated := (negb (bool_decide (hart_priv h = PrivM)) &&
        bv_bit (csr_medeleg (hart_csr h)) (Z.to_N cause))%bool in
       let vec := if delegated then csr_stvec (hart_csr h) else csr_mtvec (hart_csr h) in
       bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)).
  { exact (Hvec cause). }
  pose proof (scalar_exact_board_ecall_typed_ram_round
      initial_ram disk sectors sys h s (input_step_no i) txns tlb ic fetched tf
      (conj Hreach (conj Hcoherent Hboundary)) Hwait Hnone Hepc Hsd
      Hmachine Hvector Hmatch Hsuccess)
    as (sys1 & h1 & s1 & trace1 & canonical & Hendpoint & Hsysdef & Hobservation
        & Hround & Hcandidate).
  assert (Hround' : scalar_exact_board_ram_outcome_round initial_ram disk sectors
      (ScalarAccessExactBoardEcallTypedRound.ecall_input sys (input_step_no i))
      sys h s false sys1 h1 s1 trace1 canonical) by exact Hround.
  assert (Hcanonical_outcome :
      macro_boundary_outcome canonical = HTrap false cause (Z_to_bv 64 0)).
  { rewrite Hobservation. reflexivity. }
  destruct (scalar_exact_board_ecall_routed_aperture_round_replace_source
      initial_ram disk sectors
      (ScalarAccessExactBoardEcallTypedRound.ecall_input sys (input_step_no i))
      sys sysbody sys1 h h1 source_end s s1 false trace1 canonical
      event_txns txns 4 (sync_instruction_word MachineEcall) tlb ic
      Hround' Hcanonical_outcome Hendpoint eq_refl
      (fun pa Hallow =>
        proj1 (scalar_sail_board_fetch_pma_allows_iff_range
          0x80000000 0 pa W2 ltac:(lia)) Hallow)
      Hcoherent (proj1 Hmatch) (proj1 (proj2 Hmatch)) Hdecode
      (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary)
      Hstep Hrequests Hroute
      ltac:(rewrite Hsysdef; reflexivity))
    as (actual & Hactual_obs & -> & _ & Hactual_round).
  destruct (scalar_exact_board_ram_outcome_match_actual_run
      initial_ram disk sectors
      (ScalarAccessExactBoardEcallTypedRound.ecall_input sys (input_step_no i)) i
      sys h s false sys1 source_end s1 trace1 actual
      waiting final final_mem trace
      eq_refl (eq_sym Hexit) (eq_sym (Hticks false))
      Hactual_round Hcandidate Hrun)
    as (Hwaiting & _ & Hmem & _ & Hmatched).
  exists sys1, actual. exact (conj Hwaiting (conj Hmem (conj Hactual_obs Hmatched))).
Qed.

End GeneratedSoftwareTrapApertureRound.
