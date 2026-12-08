(** * PC and counter effects of a finite WFI budget *)
From Stdlib Require Import List PeanoNat ZArith NArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiWaitingEndpoint.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_source_wfi_budget_counters `{FloatOps}
    ram_size fuel first_pending sys h inputs sysf hf :
  let idle := Nat.min fuel first_pending in
  let wakes := Nat.ltb first_pending fuel in
  let count := Nat.min fuel (S first_pending) in
  let before := hart_csr h in
  let after := hart_csr hf in
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs
    (repeat HWfiIdle idle ++ if wakes then [HWfiWake] else []) sysf hf ->
  hart_pc hf = (if wakes then bv_add_Z (hart_pc h) 4 else hart_pc h) /\
  csr_mcountinhibit after = csr_mcountinhibit before /\
  csr_minstret after =
    (if wakes && negb (bv_bit (csr_mcountinhibit before) 2%N)
     then bv_add_Z (csr_minstret before) 1 else csr_minstret before) /\
  csr_mcycle after =
    (if bv_bit (csr_mcountinhibit before) 0%N then csr_mcycle before
     else bv_add_Z (csr_mcycle before) (Z.of_nat count)).
Proof.
  intros idle wakes count before after Hsource.
  unfold wakes in Hsource |- *.
  destruct (Nat.ltb first_pending fuel) eqn:Hbudget.
  - apply Nat.ltb_lt in Hbudget.
    assert (Hidle : idle = first_pending).
    { unfold idle. apply Nat.min_r. lia. }
    assert (Hcount : count = S idle).
    { unfold count. rewrite Nat.min_r by lia. now rewrite Hidle. }
    pose proof (scalar_exact_board_source_wfi_wake_cycle_delta
      _ _ _ _ _ _ _ idle Hsource eq_refl) as Hcycle.
    pose proof (scalar_exact_board_source_wfi_wake_pc _ _ _ _ _ _ _ idle Hsource eq_refl) as Hpc.
    destruct (scalar_exact_board_source_wfi_wake_counters _ _ _ _ _ _ _ idle Hsource eq_refl)
      as (Hinh & Hretire & _).
    rewrite Hcount. exact (conj Hpc (conj Hinh (conj Hretire Hcycle))).
  - apply Nat.ltb_ge in Hbudget.
    assert (Hlength : (fuel <= S first_pending)%nat) by lia.
    assert (Hcount : count = idle).
    { unfold count, idle. now rewrite (Nat.min_l fuel _ Hbudget), (Nat.min_l fuel _ Hlength). }
    rewrite app_nil_r in Hsource.
    assert (Hhart : hf = Nat.iter idle tick_waiting_hart h).
    { exact (scalar_exact_board_source_wfi_idle_endpoint _ _ _ _ _ _ _ Hsource idle eq_refl). }
    destruct (scalar_wfi_idle_iter_counters h idle) as (Hinh & Hretire & Hcycle).
    unfold after. rewrite Hhart, Hcount.
    split; [apply scalar_wfi_idle_iter_pc|].
    split; [exact Hinh|]. split; [exact Hretire|].
    change (csr_mcycle (hart_csr (Nat.iter idle tick_waiting_hart h)) =
      if bv_bit (csr_mcountinhibit before) 0%N then csr_mcycle before
      else bv_add_Z (csr_mcycle before) (Z.of_nat idle)).
    rewrite Hcycle.
    unfold before.
    destruct (bv_bit (csr_mcountinhibit (hart_csr h)) 0%N).
    + exact (scalar_wfi_cycle_iter idle true (csr_mcycle (hart_csr h))).
    + exact (scalar_wfi_cycle_iter idle false (csr_mcycle (hart_csr h))).
Qed.
