(** * Trap-entry registers after a waiting WFI retires *)
From Stdlib Require Import List ZArith NArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome TrapEquivEntry TrapEquivProjection
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiWaitingEndpoint.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_wfi_idle_iter_priv h count :
  hart_priv (Nat.iter count tick_waiting_hart h) = hart_priv h.
Proof.
  induction count as [|count IH]; [reflexivity|exact IH].
Qed.

Theorem scalar_exact_board_timer_trap_endpoint_after_wfi `{FloatOps}
    ram_size sys h inputs sysf hf count :
  let cause := interrupt_code IrqMTimer in
  let next := apply_trap hf true cause (Z_to_bv 64 0) in
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs
    (repeat HWfiIdle count ++ [HWfiWake]) sysf hf ->
  hart_priv h = PrivM ->
  legalize_epc (hart_pc hf) = hart_pc hf ->
  hart_priv next = PrivM /\
  hart_pc next = trap_vector_pc (csr_mtvec (hart_csr hf)) true cause /\
  csr_mepc (hart_csr next) = bv_add_Z (hart_pc h) 4 /\
  csr_mcause (hart_csr next) = trap_cause_word true cause /\
  csr_mtval (hart_csr next) = Z_to_bv 64 0.
Proof.
  intros cause next Hsource Hpriv Hepc.
  pose proof (scalar_exact_board_source_wfi_wake_endpoint _ _ _ _ _ _ _
    Hsource count eq_refl) as Hhart.
  assert (Hprivf : hart_priv hf = PrivM).
  { rewrite Hhart.
    change (hart_priv (Nat.iter count tick_waiting_hart h) = PrivM).
    now rewrite scalar_wfi_idle_iter_priv. }
  split; [now apply apply_trap_machine_priv|].
  split; [now apply apply_trap_machine_pc|].
  split.
  - unfold next. rewrite apply_trap_machine_mepc by exact Hprivf.
    rewrite Hepc.
    exact (scalar_exact_board_source_wfi_wake_pc _ _ _ _ _ _ _ count Hsource eq_refl).
  - split; [now apply apply_trap_machine_mcause|now apply apply_trap_machine_mtval].
Qed.

Local Lemma scalar_wfi_machine_trap_counters h cause tval :
  hart_priv h = PrivM ->
  let before := hart_csr h in
  let after := hart_csr (apply_trap h true cause tval) in
  csr_mcountinhibit after = csr_mcountinhibit before /\
  csr_minstret after = csr_minstret before /\
  csr_mcycle after =
    if bv_bit (csr_mcountinhibit before) 0%N then csr_mcycle before
    else bv_add_Z (csr_mcycle before) 1.
Proof.
  intro Hpriv. cbn beta zeta.
  unfold apply_trap, take_trap. rewrite Hpriv.
  split; [reflexivity|]. split; [reflexivity|].
  change ((if negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0%N)
    then bv_add_Z (csr_mcycle (hart_csr h)) 1 else csr_mcycle (hart_csr h)) =
    (if bv_bit (csr_mcountinhibit (hart_csr h)) 0%N
     then csr_mcycle (hart_csr h) else bv_add_Z (csr_mcycle (hart_csr h)) 1)).

  now destruct (bv_bit (csr_mcountinhibit (hart_csr h)) 0%N).
Qed.

Corollary scalar_exact_board_timer_trap_counters_after_wfi `{FloatOps}
    ram_size sys h inputs sysf hf count :
  let cause := interrupt_code IrqMTimer in
  let next := apply_trap hf true cause (Z_to_bv 64 0) in
  let before := hart_csr h in
  let after := hart_csr next in
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs
    (repeat HWfiIdle count ++ [HWfiWake]) sysf hf ->
  hart_priv h = PrivM ->
  csr_mcountinhibit after = csr_mcountinhibit before /\
  csr_minstret after =
    (if bv_bit (csr_mcountinhibit before) 2%N then csr_minstret before
     else bv_add_Z (csr_minstret before) 1) /\
  csr_mcycle after =
    (if bv_bit (csr_mcountinhibit before) 0%N then csr_mcycle before
     else bv_add_Z (csr_mcycle before) (Z.of_nat (S (S count)))).
Proof.
  intros cause next before after Hsource Hpriv.
  pose proof (scalar_exact_board_source_wfi_wake_endpoint _ _ _ _ _ _ _
    Hsource count eq_refl) as Hhart.
  assert (Hprivf : hart_priv hf = PrivM).
  { rewrite Hhart.
    change (hart_priv (Nat.iter count tick_waiting_hart h) = PrivM).
    now rewrite scalar_wfi_idle_iter_priv. }
  destruct (scalar_wfi_machine_trap_counters hf cause (Z_to_bv 64 0) Hprivf)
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
