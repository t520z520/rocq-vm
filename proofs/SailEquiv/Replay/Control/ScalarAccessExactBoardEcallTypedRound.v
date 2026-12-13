(** One typed exact-RAM round for an actual 32-bit ECALL at an arbitrary
    reachable exact-board boundary.  This is the suffix seam after a
    compute/branch schedule: the caller supplies the concrete fetch match. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast Hart CSR Decode FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardEcallMatchedCore.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRoutedEbreakClassifier.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import RamWriteAdapter.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import EcallEbreakEquiv_ActiveMacro.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import SailBoardInputs.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchTotal.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchCoherence.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardBoundaryComposition.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.
Import ListNotations.
Open Scope Z_scope.

Local Definition ecall_board := sail_rva20s64_board_config 0x80000000.
Local Definition ecall_cfg := board_to_platform_cfg ecall_board 0.
Local Definition ecall_bus :=
  ram_bus_step (vb_ram_base ecall_board) (vb_ram_size ecall_board).
Local Definition ecall_handle := sail_scalar_physical_effects ecall_board.
Local Definition ecall_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ecall_input (sys : SysState) (n : Z) : macro_input :=
  {| input_irqs := derive_irqs ecall_board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := n;
     input_exit_wait := false; input_tick := fun _ => true |}.

Theorem scalar_exact_board_ecall_typed_ram_round `{FloatOps}
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z)
    (sys : SysState) (h : HartState) (s : ST.regstate) (n : Z)
    (txns : list BusTxn) (tlb : TlbState) (ic : ICacheState)
    (fetched : ST.regstate) (tf : list SailEvent) :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs ecall_board sys 0) (clint_mtime (sys_clint sys)) = None ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  (let delegated := (negb (bool_decide (hart_priv h = PrivM)) &&
      bv_bit (csr_medeleg (hart_csr h)) (Z.to_N (exception_code (scalar_source_ecall_exception h))))%bool in
   delegated = false -> bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
     bv_bit (csr_mstatus (hart_csr h)) 38 = false) ->
  (let delegated := (negb (bool_decide (hart_priv h = PrivM)) &&
      bv_bit (csr_medeleg (hart_csr h)) (Z.to_N (exception_code (scalar_source_ecall_exception h))))%bool in
   let vec := if delegated then csr_stvec (hart_csr h) else csr_mtvec (hart_csr h) in
   bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    (sys_rom sys) (sys_ram sys) txns
    (FetchOk 4 (sync_instruction_word MachineEcall) (Some I_ECall) tlb ic)
    (ST.F_Base (sync_instruction_word MachineEcall)) tlb fetched tf ->
  Forall scalar_ram_load_store_success txns ->
  exists sys' h' final trace observation,
    h' = apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0) /\
    sys' = scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) /\
    observation = mkHartMacroObservation (HTrap false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0)) txns /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors
      (ecall_input sys n) sys h s false sys' h' final trace observation /\
    sail_macro_step ecall_handle n false (fun _ => true)
      s (ecall_memory sys) false final (ecall_memory sys') trace.
Proof.
  intros Hinv Hwait Hnone Hepc Hsd Hmachine Hvec Hmatch Hsuccess.
  pose proof Hinv as (Hreach & Hcoherent & Hboundary).
  set (irqs := derive_irqs ecall_board sys 0).
  set (mtime := clint_mtime (sys_clint sys)).
  set (hread := set_icache (set_tlb h tlb) ic).
  set (htrap := apply_trap hread false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0)).
  set (sysfinal := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  destruct (scalar_exact_board_ecall_from_matched_fetch
      sys h s n txns tlb ic fetched tf
      Hboundary Hwait Hnone Hepc Hsd Hmachine Hvec Hmatch Hsuccess)
    as (final & trace & Hsource & Hrun & Hobserved & Hclock & Hexact & Hcontrols).
  pose proof Hmatch as (Hfetch & Hbus & _).
  destruct Hclock as [Hmacro Hfilter].
  pose proof (scalar_macro_execution_schedule _ _ _ _ _ _ _ _ Hmacro) as Hsilent.
  assert (Hclock : scalar_board_clocked_macro_execution
      ecall_board n sys h s sysfinal htrap final).
  { constructor; assumption. }
  assert (Hic : icache_byte_matches_ram (sys_ram sys) ic).
  { pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000
      h (sys_ram sys) txns 4 (sync_instruction_word MachineEcall)
      (Some I_ECall) tlb ic (sys_ram sys) ltac:(lia) Hcoherent Hfetch Hbus)
      as [Hic _]. exact Hic. }
  assert (Htrap_ic : hart_icache htrap = ic).
  { unfold htrap, hread, apply_trap. unfold take_trap. cbn beta zeta. destruct (_ && _); reflexivity. }
  assert (Hinv' : scalar_exact_board_fetch_fault_invariant
      initial_ram disk sectors sysfinal htrap final).
  { unfold scalar_exact_board_fetch_fault_invariant. split.
    - eapply rt_trans; [exact Hreach|].
      now apply scalar_exact_board_silent_steps_reachable.
    - split.
      + change (icache_byte_matches_ram (sys_ram sysfinal) (hart_icache htrap)).
        unfold sysfinal. change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
        rewrite Htrap_ic. exact Hic.
      + exact Hexact. }
  assert (Hram : sys_ram sysfinal = sys_ram sys) by reflexivity.
  assert (Hround : scalar_exact_board_ram_outcome_round initial_ram disk sectors
      (ecall_input sys n) sys h s false sysfinal htrap final trace
      (mkHartMacroObservation (HTrap false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0)) txns)).
  { constructor.
    - change (hart_labeled_macro_step translate_addr_direct ecall_cfg irqs mtime
        ecall_bus h (sys_ram sys)
        (mkHartMacroObservation (HTrap false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0)) txns) htrap (sys_ram sysfinal)).
      rewrite Hram. exact Hsource.
    - exact Hobserved.
    - exact Hclock.
    - exact Hinv'.
    - exact Hcontrols. }
  exists sysfinal, htrap, final, trace,
    (mkHartMacroObservation (HTrap false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0)) txns).
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [exact Hround|exact Hrun].
Qed.
