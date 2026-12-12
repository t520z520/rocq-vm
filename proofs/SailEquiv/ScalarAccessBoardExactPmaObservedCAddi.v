(** * C.ADDI retirement from the observed instruction fields *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus RvcDecode RvcAddiComposition
  RvcEquiv_AluMacro ScalarAccessBoardDispatchRvcAluCoverage
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcAlu.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_reachable_observed_c_addi_retires `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace :
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let typed := fun info : ST.instr_info =>
    sail_macro_observation handle step_no false initial s mem waiting trace
      (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  (forall info, typed info ->
    ST.instr_info_compressed info = true /\
    forall half : word16, ST.instr_info_instbits info = bv_zero_extend 32 half ->
      bv_extract 0 2 half = Z_to_bv 2 1 /\
      bv_extract 13 3 half = Z_to_bv 3 0 /\
      bv_extract 7 5 half <> rvc_x0) ->
  exists (info : ST.instr_info) (half : word16) fetch_txns tlb ic body rd,
    let retired := set_sbuf (retire_rvc_body h body rd tlb ic) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
    typed info /\ ST.instr_info_compressed info = true /\
    ST.instr_info_instbits info = bv_zero_extend 32 half /\
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 2 (zext32 half) (Some (vm_rvc_body body rd)) tlb ic) /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation HRetired fetch_txns) retired ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final retired final /\
    waiting = false /\ final_mem = mem /\ scalar_board_controls_preserved s final.
Proof.
  intros ram mem initial typed Hinvariant Hactual Hretired Hfields.
  apply (scalar_exact_board_reachable_observed_rvc_alu_retires
    initial_ram disk sectors sys h s step_no waiting final final_mem trace
    Hinvariant Hactual Hretired).
  intros info Htyped.
  destruct (Hfields info Htyped) as (Hcompressed & Hshape).
  split; [exact Hcompressed|].
  intros half Hbits.
  destruct (Hshape half Hbits) as (Hq & Hf & Hrd).
  apply (scalar_rvc_c_addi_field_certificate half (rvc_imm6 half) (bv_extract 7 5 half)).
  - exact (rvc_ci_fields_intro half (bv_extract 7 5 half) Hq Hf eq_refl).
  - intros Heq. apply Hrd. injection Heq as Hreg. apply bv_eq. exact Hreg.
Qed.
