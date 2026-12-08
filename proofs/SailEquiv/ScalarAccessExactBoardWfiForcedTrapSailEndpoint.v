(** * PC and counter projections for the actual forced WFI trap *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge ClockBridge PCBridge HartStateEquiv
  SeqMacroOutcome ScalarAccessExactBoardWfiWaitingSchedule
  ScalarAccessExactBoardWfiForcedTrapEndpoint.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_forced_wfi_trap_sail_endpoint `{FloatOps}
    ram_size sys h s inputs sysf hf final count :
  let cause := exception_code ExcIllegalInstr in
  let next := apply_trap hf false cause (Z_to_bv 64 0x10500073) in
  let delegated := bv_bit (csr_medeleg (hart_csr hf)) (Z.to_N cause) in
  let vector := if delegated then csr_stvec (hart_csr hf) else csr_mtvec (hart_csr hf) in
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs
    (repeat HWfiIdle count) sysf hf ->
  hart_priv hf = PrivS ->
  R_hart h s ->
  R_hart next final ->
  sail_pc final = trap_vector_pc vector false cause /\
  ST.register_lookup sail_minstret_reg final = ST.register_lookup sail_minstret_reg s /\
  ST.register_lookup sail_mcycle_reg final =
    if bv_bit (csr_mcountinhibit (hart_csr h)) 0%N then
      ST.register_lookup sail_mcycle_reg s
    else bv_add_Z (ST.register_lookup sail_mcycle_reg s) (Z.of_nat (S count)).
Proof.
  intros cause next delegated vector Hsource Hpriv Hinitial Hfinal.
  pose proof (R_hart_pc next final Hfinal) as Hpc.
  unfold R_pc in Hpc.
  pose proof (scalar_exact_board_forced_wfi_trap_endpoint
    ram_size sys h inputs sysf hf count Hsource Hpriv) as Hvectors.
  pose proof (scalar_exact_board_forced_wfi_trap_counters
    ram_size sys h inputs sysf hf count Hsource) as (_ & Hretire & Hcycle).
  unfold vector.
  split.
  - unfold delegated, cause.
    cbv zeta in Hvectors.
    destruct (bv_bit (csr_medeleg (hart_csr hf)) (Z.to_N (exception_code ExcIllegalInstr)));
      exact (eq_trans (eq_sym Hpc) (proj1 (proj2 Hvectors))).
  - split.
    + exact (eq_trans (eq_sym (R_hart_minstret next final Hfinal))
        (eq_trans Hretire (R_hart_minstret h s Hinitial))).
    + rewrite <- (R_hart_mcycle next final Hfinal), <- (R_hart_mcycle h s Hinitial).
      exact Hcycle.
Qed.
