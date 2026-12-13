(** Cold-reset upper instruction and a compressed ALU suffix with one RAM bound. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailPhysicalBus SailScalarPhysicalBus SailMacro SailIrqUpdate MacroSchedule
  SeqMacroOutcome ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRamOutcomeScheduleAppend
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessExactBoardResetLuiSynchronized
  ScalarAccessExactBoardResetRegisterSuccessorFetch ScalarAccessExactBoardBareRvcRamSchedule
  ScalarAccessExactBoardBareRvcRamProgram
  ScalarAccessExactBoardResetRvcProgramFromLength
  ScalarAccessExactBoardResetLuiRvcProgram ScalarAccessExactBoardResetAuipcRvcProgram
  BareFetch PCBridge ClockBridge
  TryStepSuccess IrqEquivUpdateFull PrivEquiv_MretSretMacro XRegBridge DecodeEquiv_Upper ExecEquiv_Upper.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition reset_input sys : macro_input :=
  {| input_irqs := derive_irqs board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := 0;
     input_exit_wait := false; input_tick := fun _ => true |}.

Theorem scalar_exact_board_reset_lui_rvc_program_schedule_from_global_bound
    `{FloatOps} ram disk sectors (uimm : bv 20) (rd_lui : reg_id) code :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4) in
  let first := tick_clock_state (successful_try_step_state (sail_xwrite entry rd_lui (upper_imm uimm))) in
  ram_word32 ram (hart_pc h) = encode_upper ST.LUI uimm rd_lui ->
  scalar_bare_rvc_ram_encoded ram (Z_to_bv 64 0x80000004) code ->
  0x80000004 + 2 * Z.of_nat (length code) <= 0x100000000 ->
  exists sys1 trace inputs boundaries observations sysf hf sf,
    scalar_exact_board_ram_outcome_schedule ram disk sectors sys h s
      (reset_input sys :: inputs) ((false, first, memory sys1, trace) :: boundaries)
      (mkHartMacroObservation HRetired (fetch32_txns ram (hart_pc h)) :: observations) sysf hf /\
    length observations = length code /\
    scalar_ram_outcome_last_state first boundaries = sf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    memory sysf = memory sys.
Proof.
  intros sys h s sampled entry first Hword Hencoded Hbound.
  assert (Hprogram :
    scalar_bare_rvc_ram_program ram (csr_pmp (hart_csr h)) (Z_to_bv 64 0x80000004) code).
  { apply scalar_bare_rvc_ram_program_from_global_bound.
    - exact Hencoded.
    - change (0x80000000 <= 0x80000004). lia.
    - exact Hbound.
    - left. reflexivity. }
  exact (scalar_exact_board_reset_lui_rvc_program_schedule ram disk sectors
    uimm rd_lui code Hword Hprogram).
Qed.

Theorem scalar_exact_board_reset_auipc_rvc_program_schedule_from_global_bound
    `{FloatOps} ram disk sectors (uimm : bv 20) (rd_auipc : reg_id) code :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4) in
  let value := bv_add (sail_pc entry) (upper_imm uimm) in
  let first := tick_clock_state (successful_try_step_state
    (sail_xwrite entry rd_auipc value)) in
  ram_word32 ram (hart_pc h) = encode_upper ST.AUIPC uimm rd_auipc ->
  scalar_bare_rvc_ram_encoded ram (Z_to_bv 64 0x80000004) code ->
  0x80000004 + 2 * Z.of_nat (length code) <= 0x100000000 ->
  exists sys1 trace inputs boundaries observations sysf hf sf,
    scalar_exact_board_ram_outcome_schedule ram disk sectors sys h s
      (reset_input sys :: inputs) ((false, first, memory sys1, trace) :: boundaries)
      (mkHartMacroObservation HRetired (fetch32_txns ram (hart_pc h)) :: observations) sysf hf /\
    length observations = length code /\
    scalar_ram_outcome_last_state first boundaries = sf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    memory sysf = memory sys.
Proof.
  intros sys h s sampled entry value first Hword Hencoded Hbound.
  assert (Hprogram :
    scalar_bare_rvc_ram_program ram (csr_pmp (hart_csr h)) (Z_to_bv 64 0x80000004) code).
  { apply scalar_bare_rvc_ram_program_from_global_bound.
    - exact Hencoded.
    - change (0x80000000 <= 0x80000004). lia.
    - exact Hbound.
    - left. reflexivity. }
  exact (scalar_exact_board_reset_auipc_rvc_program_schedule ram disk sectors
    uimm rd_auipc code Hword Hprogram).
Qed.
