(** Thin arbitrary-run adapter for the certified TW Supervisor WFI trap. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRunDeterminism.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailBoardInputs.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPmpSlot16CertifiedSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardWfiForcedTrapMacroAgreement.

Import ListNotations.
Open Scope Z_scope.

(** The existing macro-agreement theorem constructs the TW trap run and source
    event. Determinism identifies any independently supplied actual run with
    that construction, including its trace and architectural endpoint. *)
Theorem scalar_exact_board_wfi_tw_actual_run_bridge `{FloatOps}
    sys h s step_no waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let i := sail_board_macro_input 0x80000000 sys step_no true in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let effects := sail_scalar_physical_effects board in
  let cause := exception_code ExcIllegalInstr in
  let tval := Z_to_bv 64 0x10500073 in
  let trapped := apply_trap h false cause tval in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = true ->
  hart_priv h = PrivS ->
  bv_bit (csr_mstatus (hart_csr h)) mstatus_TW_bit = true ->
  pending_interrupts (hart_csr h) (derive_irqs board sys 0) (input_mtime i) = Z_to_bv 64 0 ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  (bv_bit (csr_medeleg (hart_csr h)) (Z.to_N cause) = false ->
    bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
    bv_bit (csr_mstatus (hart_csr h)) 38 = false) ->
  (let delegated := bv_bit (csr_medeleg (hart_csr h)) (Z.to_N cause) in
   let vector := if delegated then csr_stvec (hart_csr h) else csr_mtvec (hart_csr h) in
   bv_extract 0 2 vector = Z_to_bv 2 0 \/ bv_extract 0 2 vector = Z_to_bv 2 1) ->
  sail_macro_step effects step_no true (fun _ => true) s mem waiting final final_mem trace ->
  waiting = false /\ final_mem = mem /\
  hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
    (input_hart_irqs i) (input_mtime i) (bus_route_step board (MasterHart 0))
    h sys (mkHartMacroObservation (HTrap false cause tval) []) trapped sys /\
  sail_macro_observes_hart_outcome effects step_no true s mem false trace
    (HTrap false cause tval) /\
  R_hart trapped final /\
  scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  intros board i mem effects cause tval trapped Hboundary Hwait Hpriv Htw Hidle
    Hepc Hstatus Hmachine Hmode Hactual.
  destruct (scalar_exact_board_scheduled_wfi_trap_macro_agrees sys h s step_no
      Hboundary Hwait Hpriv Htw Hidle Hepc Hstatus Hmachine Hmode)
    as (Hsource & (canonical & canonical_trace & Hcanonical & Hobserved & Hframe) & Hsafe).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Hactual Hcanonical) as (Hwaiting & Hend & Hmemory & Htrace).
  subst canonical canonical_trace.
  exact (conj Hwaiting (conj Hmemory (conj Hsource (conj Hobserved (conj Hframe Hsafe))))).
Qed.
