(** * Use the incoming mepc and trap controls to prepare the actual User PMP denial *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule PCBridge ClockBridge SailIrqUpdate IrqEquivTimerProfile
  BareFetch PrivEquiv_MretSret TrapEquivEntry TrapEquivSupervisor ScalarAccessPrivPmpDenied
  ScalarAccessExactBoardBareFetchSlot16Trace ScalarAccessExactBoardPmpCsrWithMretReplay
  ScalarAccessExactBoardMretEndpointFrame ScalarAccessExactBoardAlignedPmpDenialWitness
  ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition handle := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000).

Theorem scalar_exact_board_aligned_mret_prepares_user_pmp_denial
    iret icsr s rom ram cs target operand rd immediate op dest user trace :
  let mem := mkSailPhysicalMemory rom ram in
  let epc := ST.register_lookup mepc_reg s in
  let cause := exception_code ExcIllegalInstr in
  let delegated := bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s) (Z.to_N cause) in
  scalar_exact_board_mret_round_phases iret s mem ->
  sail_macro_step handle (input_step_no iret) (input_exit_wait iret) (input_tick iret)
    s mem false user mem trace ->
  ST.register_lookup sail_priv_reg user = ST.User ->
  ST.register_lookup r_mie s = sail_zero64 ->
  Z.rem (bv_unsigned epc) 4 = 0 ->
  ram_word32 ram epc = scalar_priv_pmp_word target operand rd immediate op ->
  scalar_priv_pmp_denied target PrivU ->
  Sail.tvec_addr
    (if delegated then ST.register_lookup sail_stvec_reg s else ST.register_lookup sail_mtvec_reg s)
    (Z_to_bv 64 cause) = Some dest ->
  scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs PrivU user ram ->
  scalar_exact_board_privilege_denied_pmp_bare_round_phases icsr user mem.
Proof.
  intros mem epc cause delegated Hphase Hrun Huser Hmie Hpc Hword Htarget Hvec Hdomain.
  destruct (scalar_exact_board_mret_endpoint_frame iret s mem false user mem trace Hphase Hrun)
    as (_ & _ & Hreturn & Hframe).
  destruct Hphase as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    HS & Hactive & Htrigger & _ & _ & _ & _ & _ & Help & _).
  refine (scalar_exact_board_aligned_user_pmp_denied_phases_from_configured_state
    icsr user rom ram cs target operand rd immediate op dest
    _ _ _ Huser _ _ _ _ Htarget Hdomain _).
  - rewrite Hframe by (cbn [scalar_mret_preserved_user_entry_registers List.In]; tauto). exact HS.
  - rewrite Hframe by (cbn [scalar_mret_preserved_user_entry_registers List.In]; tauto). exact Hactive.
  - rewrite Hframe by (cbn [scalar_mret_preserved_user_entry_registers List.In]; tauto). exact Htrigger.
  - rewrite Hframe by (cbn [scalar_mret_preserved_user_entry_registers List.In]; tauto). exact Help.
  - rewrite Hframe by (cbn [scalar_mret_preserved_user_entry_registers List.In]; tauto). exact Hmie.
  - rewrite Hreturn. exact Hpc.
  - rewrite Hreturn. exact Hword.
  - cbn zeta.
    rewrite !Hframe by (cbn [scalar_mret_preserved_user_entry_registers List.In]; tauto).
    exact Hvec.
Qed.
