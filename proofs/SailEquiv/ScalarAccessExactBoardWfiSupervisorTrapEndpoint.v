(** * Delegated supervisor trap entry and interrupt counters after WFI *)
From Stdlib Require Import List ZArith NArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome TrapEquivEntry TrapEquivProjection
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiWaitingEndpoint.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_interrupt_trap_counters h cause tval :
  let before := hart_csr h in
  let after := hart_csr (apply_trap h true cause tval) in
  csr_mcountinhibit after = csr_mcountinhibit before /\
  csr_minstret after = csr_minstret before /\
  csr_mcycle after =
    if bv_bit (csr_mcountinhibit before) 0%N then csr_mcycle before
    else bv_add_Z (csr_mcycle before) 1.
Proof.
  cbn beta zeta.
  unfold apply_trap, take_trap. cbn beta iota zeta.
  destruct (negb (bool_decide (hart_priv h = PrivM)) &&
    bv_bit (csr_mideleg (hart_csr h)) (Z.to_N cause));
    (split; [reflexivity|]; split; [reflexivity|]);
    change ((if negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0%N)
    then bv_add_Z (csr_mcycle (hart_csr h)) 1 else csr_mcycle (hart_csr h)) =
    (if bv_bit (csr_mcountinhibit (hart_csr h)) 0%N
     then csr_mcycle (hart_csr h) else bv_add_Z (csr_mcycle (hart_csr h)) 1));
    now destruct (bv_bit (csr_mcountinhibit (hart_csr h)) 0%N).
Qed.

Corollary scalar_exact_board_interrupt_trap_counters_after_wfi `{FloatOps}
    ram_size sys h inputs sysf hf count irq :
  let cause := interrupt_code irq in
  let next := apply_trap hf true cause (Z_to_bv 64 0) in
  let before := hart_csr h in
  let after := hart_csr next in
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs
    (repeat HWfiIdle count ++ [HWfiWake]) sysf hf ->
  csr_mcountinhibit after = csr_mcountinhibit before /\
  csr_minstret after =
    (if bv_bit (csr_mcountinhibit before) 2%N then csr_minstret before
     else bv_add_Z (csr_minstret before) 1) /\
  csr_mcycle after =
    (if bv_bit (csr_mcountinhibit before) 0%N then csr_mcycle before
     else bv_add_Z (csr_mcycle before) (Z.of_nat (S (S count)))).
Proof.
  intros cause next before after Hsource.
  destruct (scalar_interrupt_trap_counters hf cause (Z_to_bv 64 0))
    as (Htrapinh & Htrapret & Htrapcy).
  destruct (scalar_exact_board_source_wfi_wake_counters _ _ _ _ _ _ _ count Hsource eq_refl)
    as (Hinh & Hret & _).
  pose proof (scalar_exact_board_source_wfi_wake_cycle_delta
    _ _ _ _ _ _ _ count Hsource eq_refl) as Hcy.
  unfold before, after, next. rewrite Htrapinh, Htrapret, Htrapcy, Hinh, Hcy.
  split; [reflexivity|]. split.
  - now destruct (bv_bit (csr_mcountinhibit (hart_csr h)) 2%N).
  - destruct (bv_bit (csr_mcountinhibit (hart_csr h)) 0%N); [reflexivity|].
    rewrite <- bv_add_Z_add_l, Nat2Z.inj_succ.
    f_equal. lia.
Qed.

Theorem scalar_exact_board_supervisor_trap_endpoint_after_wfi `{FloatOps}
    ram_size sys h inputs sysf hf count :
  let cause := interrupt_code IrqSTimer in
  let next := apply_trap hf true cause (Z_to_bv 64 0) in
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs
    (repeat HWfiIdle count ++ [HWfiWake]) sysf hf ->
  hart_priv hf = PrivS ->
  bv_bit (csr_mideleg (hart_csr hf)) 5%N = true ->
  legalize_epc (hart_pc hf) = hart_pc hf ->
  hart_priv next = PrivS /\
  hart_pc next = trap_vector_pc (csr_stvec (hart_csr hf)) true cause /\
  csr_sepc (hart_csr next) = bv_add_Z (hart_pc h) 4 /\
  csr_scause (hart_csr next) = trap_cause_word true cause /\
  csr_stval (hart_csr next) = Z_to_bv 64 0.
Proof.
  intros cause next Hsource Hpriv Hdeleg Hepc.
  pose proof (scalar_exact_board_source_wfi_wake_pc _ _ _ _ _ _ _ count Hsource eq_refl) as Hpc.
  assert (Hdelegated : negb (bool_decide (hart_priv hf = PrivM)) &&
    bv_bit (csr_mideleg (hart_csr hf)) (Z.to_N cause) = true).
  { rewrite Hpriv. change (bv_bit (csr_mideleg (hart_csr hf)) 5%N = true). exact Hdeleg. }
  unfold next, apply_trap, take_trap. cbn beta iota zeta.
  rewrite Hdelegated.
  split; [reflexivity|]. split; [reflexivity|].
  split.
  - change (legalize_epc (hart_pc hf) = bv_add_Z (hart_pc h) 4). now rewrite Hepc.
  - split; reflexivity.
Qed.
