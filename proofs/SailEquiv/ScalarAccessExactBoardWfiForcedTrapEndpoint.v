(** * Architectural endpoint of the illegal WFI trap after a finite idle prefix *)
From Stdlib Require Import List ZArith NArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome TrapEquivEntry
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiWaitingEndpoint.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_synchronous_trap_counters h cause tval :
  let before := hart_csr h in
  let after := hart_csr (apply_trap h false cause tval) in
  csr_mcountinhibit after = csr_mcountinhibit before /\
  csr_minstret after = csr_minstret before /\
  csr_mcycle after =
    if bv_bit (csr_mcountinhibit before) 0%N then csr_mcycle before
    else bv_add_Z (csr_mcycle before) 1.
Proof.
  cbn beta zeta.
  unfold apply_trap, take_trap. cbn beta iota zeta.
  destruct (negb (bool_decide (hart_priv h = PrivM)) &&
    bv_bit (csr_medeleg (hart_csr h)) (Z.to_N cause));
    (split; [reflexivity|]; split; [reflexivity|]);
    change ((if negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0%N)
    then bv_add_Z (csr_mcycle (hart_csr h)) 1 else csr_mcycle (hart_csr h)) =
    (if bv_bit (csr_mcountinhibit (hart_csr h)) 0%N
     then csr_mcycle (hart_csr h) else bv_add_Z (csr_mcycle (hart_csr h)) 1));
    now destruct (bv_bit (csr_mcountinhibit (hart_csr h)) 0%N).
Qed.

Theorem scalar_exact_board_forced_wfi_trap_counters `{FloatOps}
    ram_size sys h inputs sysf hf count :
  let cause := exception_code ExcIllegalInstr in
  let next := apply_trap hf false cause (Z_to_bv 64 0x10500073) in
  let before := hart_csr h in
  let after := hart_csr next in
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs
    (repeat HWfiIdle count) sysf hf ->
  csr_mcountinhibit after = csr_mcountinhibit before /\
  csr_minstret after = csr_minstret before /\
  csr_mcycle after =
    (if bv_bit (csr_mcountinhibit before) 0%N then csr_mcycle before
     else bv_add_Z (csr_mcycle before) (Z.of_nat (S count))).
Proof.
  intros cause next before after Hsource.
  destruct (scalar_synchronous_trap_counters hf cause (Z_to_bv 64 0x10500073))
    as (Htrapinh & Htrapret & Htrapcy).
  pose proof (scalar_exact_board_source_wfi_idle_endpoint
    _ _ _ _ _ _ _ Hsource count eq_refl) as Hhart.
  destruct (scalar_wfi_idle_iter_counters h count) as (Hinh & Hret & Hcy).
  unfold before, after, next. rewrite Htrapinh, Htrapret, Htrapcy.
  rewrite Hhart, Hinh, Hret, Hcy.
  split; [reflexivity|]. split; [reflexivity|].
  destruct (bv_bit (csr_mcountinhibit (hart_csr h)) 0%N).
  - exact (scalar_wfi_cycle_iter count true (csr_mcycle (hart_csr h))).
  - transitivity (bv_add_Z (bv_add_Z (csr_mcycle (hart_csr h)) (Z.of_nat count)) 1).
    + exact (f_equal (fun cycle => bv_add_Z cycle 1)
        (scalar_wfi_cycle_iter count false (csr_mcycle (hart_csr h)))).
    + rewrite <- bv_add_Z_add_l, Nat2Z.inj_succ.
      f_equal.
Qed.

Theorem scalar_exact_board_forced_wfi_trap_endpoint `{FloatOps}
    ram_size sys h inputs sysf hf count :
  let cause := exception_code ExcIllegalInstr in
  let tval := Z_to_bv 64 0x10500073 in
  let next := apply_trap hf false cause tval in
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs
    (repeat HWfiIdle count) sysf hf ->
  hart_priv hf = PrivS ->
  if bv_bit (csr_medeleg (hart_csr hf)) (Z.to_N cause) then
    hart_priv next = PrivS /\
    hart_pc next = trap_vector_pc (csr_stvec (hart_csr hf)) false cause /\
    csr_sepc (hart_csr next) = legalize_epc (hart_pc h) /\
    csr_scause (hart_csr next) = trap_cause_word false cause /\
    csr_stval (hart_csr next) = tval
  else
    hart_priv next = PrivM /\
    hart_pc next = trap_vector_pc (csr_mtvec (hart_csr hf)) false cause /\
    csr_mepc (hart_csr next) = legalize_epc (hart_pc h) /\
    csr_mcause (hart_csr next) = trap_cause_word false cause /\
    csr_mtval (hart_csr next) = tval.
Proof.
  intros cause tval next Hsource Hpriv.
  pose proof (scalar_exact_board_source_wfi_idle_endpoint
    _ _ _ _ _ _ _ Hsource count eq_refl) as Hhart.
  assert (Hpc : hart_pc hf = hart_pc h).
  { rewrite Hhart. apply scalar_wfi_idle_iter_pc. }
  unfold next, apply_trap, take_trap. cbn beta iota zeta.
  rewrite Hpriv.
  change (negb (bool_decide (PrivS = PrivM))) with true.
  cbn [andb].
  destruct (bv_bit (csr_medeleg (hart_csr hf)) (Z.to_N cause));
    (split; [reflexivity|]; split; [reflexivity|]).
  all: split; [change (legalize_epc (hart_pc hf) = legalize_epc (hart_pc h));
    now rewrite Hpc| split; reflexivity].
Qed.
