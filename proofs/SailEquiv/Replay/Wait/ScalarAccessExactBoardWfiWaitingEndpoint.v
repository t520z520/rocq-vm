(** * Architectural endpoint of a finite WFI wait that ends in a wake *)
From Stdlib Require Import List PeanoNat ZArith NArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome ScalarAccessBoardWaiting
  ScalarAccessExactBoardWfiWaitingSchedule.

Import ListNotations.

Theorem scalar_exact_board_source_wfi_wake_endpoint `{FloatOps}
    ram_size sys h inputs labels sysf hf :
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf ->
  forall count, labels = repeat HWfiIdle count ++ [HWfiWake] ->
    hf = retire_waiting_wfi (Nat.iter count tick_waiting_hart h).
Proof.
  induction 1 as [sys h | sys h step_no outcome next h' inputs labels sysf hf
    Hwaiting Hmacro Hendpoint Hsource Htail IH]; intros count Hshape.
  - destruct count; discriminate.
  - set (board := sail_rva20s64_board_config ram_size).
    set (irqs := derive_irqs board sys 0).
    set (mtime := clint_mtime (sys_clint sys)).
    assert (Hexit : irq_exit_wfi irqs = false) by reflexivity.
    destruct (scalar_waiting_source_unique
      (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      (board_to_platform_cfg board 0) irqs mtime h (sys_ram sys) _ _ _ Hwaiting Hexit Hmacro)
      as (Houtcome & Hhart & _).
    injection Houtcome as Houtcome.
    unfold waiting_wfi_outcome in Houtcome.
    unfold step_waiting_wfi in Hhart.
    rewrite Hexit in Houtcome, Hhart.
    destruct (bool_decide (pending_interrupts (hart_csr h) irqs mtime <> Z_to_bv 64 0));
      subst outcome; destruct count as [|count]; cbn [repeat app] in Hshape;
      try discriminate Hshape.
    + assert (Hempty : labels = []) by congruence. subst labels.
      inversion Htail; subst. reflexivity.
    + assert (Hsuffix : labels = repeat HWfiIdle count ++ [HWfiWake]) by congruence.
      specialize (IH count Hsuffix). rewrite Hhart in IH.
      now rewrite Nat.iter_succ_r.
Qed.

Lemma scalar_wfi_idle_iter_pc h count :
  hart_pc (Nat.iter count tick_waiting_hart h) = hart_pc h.
Proof.
  induction count as [|count IH]; [reflexivity|].
  change (hart_pc (Nat.iter count tick_waiting_hart h) = hart_pc h).
  exact IH.
Qed.

Corollary scalar_exact_board_source_wfi_wake_pc `{FloatOps}
    ram_size sys h inputs labels sysf hf count :
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf ->
  labels = repeat HWfiIdle count ++ [HWfiWake] ->
  hart_pc hf = bv_add_Z (hart_pc h) 4%Z.
Proof.
  intros Hschedule Hlabels.
  rewrite (scalar_exact_board_source_wfi_wake_endpoint _ _ _ _ _ _ _ Hschedule count Hlabels).
  change (bv_add_Z (hart_pc (Nat.iter count tick_waiting_hart h)) 4%Z =
    bv_add_Z (hart_pc h) 4%Z).
  now rewrite scalar_wfi_idle_iter_pc.
Qed.

Lemma scalar_wfi_idle_iter_counters h count :
  let initial := hart_csr h in
  let after := hart_csr (Nat.iter count tick_waiting_hart h) in
  let cycle_increment := fun cy =>
    if negb (bv_bit (csr_mcountinhibit initial) 0%N) then bv_add_Z cy 1%Z else cy in
  csr_mcountinhibit after = csr_mcountinhibit initial /\
  csr_minstret after = csr_minstret initial /\
  csr_mcycle after = Nat.iter count cycle_increment (csr_mcycle initial).
Proof.
  induction count as [|count IH].
  - repeat split; reflexivity.
  - cbn [Nat.iter] in *.
    set (previous := Nat.iter count tick_waiting_hart h) in *.
    cbn zeta in *.
    destruct IH as (Hinh & Hretired & Hcycle).
    split; [exact Hinh|]. split; [exact Hretired|].
    change ((if negb (bv_bit (csr_mcountinhibit (hart_csr previous)) 0%N)
             then bv_add_Z (csr_mcycle (hart_csr previous)) 1%Z
             else csr_mcycle (hart_csr previous)) =
      (if negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0%N)
       then bv_add_Z (Nat.iter count (fun cy =>
         if negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0%N)
         then bv_add_Z cy 1%Z else cy) (csr_mcycle (hart_csr h))) 1%Z
       else Nat.iter count (fun cy =>
         if negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0%N)
         then bv_add_Z cy 1%Z else cy) (csr_mcycle (hart_csr h)))).
    now rewrite Hinh, Hcycle.
Qed.

Corollary scalar_exact_board_source_wfi_wake_counters `{FloatOps}
    ram_size sys h inputs labels sysf hf count :
  let initial := hart_csr h in
  let final := hart_csr hf in
  let cycle_increment := fun cy =>
    if negb (bv_bit (csr_mcountinhibit initial) 0%N) then bv_add_Z cy 1%Z else cy in
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf ->
  labels = repeat HWfiIdle count ++ [HWfiWake] ->
  csr_mcountinhibit final = csr_mcountinhibit initial /\
  csr_minstret final =
    (if negb (bv_bit (csr_mcountinhibit initial) 2%N)
     then bv_add_Z (csr_minstret initial) 1%Z else csr_minstret initial) /\
  csr_mcycle final = Nat.iter (S count) cycle_increment (csr_mcycle initial).
Proof.
  intros initial final cycle_increment Hschedule Hlabels.
  pose proof (scalar_exact_board_source_wfi_wake_endpoint _ _ _ _ _ _ _
    Hschedule count Hlabels) as Hendpoint.
  unfold final. rewrite Hendpoint.
  set (waiting := Nat.iter count tick_waiting_hart h).
  destruct (scalar_wfi_idle_iter_counters h count) as (Hinh & Hretired & Hcycle).
  change (csr_mcountinhibit (hart_csr waiting) = csr_mcountinhibit initial) in Hinh.
  change (csr_minstret (hart_csr waiting) = csr_minstret initial) in Hretired.
  change (csr_mcycle (hart_csr waiting) =
    Nat.iter count cycle_increment (csr_mcycle initial)) in Hcycle.
  split; [exact Hinh|]. split.
  - change ((if negb (bv_bit (csr_mcountinhibit (hart_csr waiting)) 2%N)
             then bv_add_Z (csr_minstret (hart_csr waiting)) 1%Z
             else csr_minstret (hart_csr waiting)) =
      (if negb (bv_bit (csr_mcountinhibit initial) 2%N)
       then bv_add_Z (csr_minstret initial) 1%Z else csr_minstret initial)).
    now rewrite Hinh, Hretired.
  - change ((if negb (bv_bit (csr_mcountinhibit (hart_csr waiting)) 0%N)
             then bv_add_Z (csr_mcycle (hart_csr waiting)) 1%Z
             else csr_mcycle (hart_csr waiting)) =
      cycle_increment (Nat.iter count cycle_increment (csr_mcycle initial))).
    now rewrite Hinh, Hcycle.
Qed.

Lemma scalar_wfi_cycle_iter count (inhibit : bool) (initial : word64) :
  Nat.iter count (fun cy : word64 => if inhibit then cy else bv_add_Z cy 1%Z) initial =
  if inhibit then initial else bv_add_Z initial (Z.of_nat count).
Proof.
  destruct inhibit.
  - induction count as [|count IH]; [reflexivity|exact IH].
  - induction count as [|count IH].
    + symmetry. apply bv_add_Z_0.
    + change (bv_add_Z (Nat.iter count (fun cy : word64 => bv_add_Z cy 1%Z) initial) 1%Z =
        bv_add_Z initial (Z.of_nat (S count))).
      rewrite IH, <- bv_add_Z_add_l, Nat2Z.inj_succ.
      f_equal; lia.
Qed.

Corollary scalar_exact_board_source_wfi_wake_cycle_delta `{FloatOps}
    ram_size sys h inputs labels sysf hf count :
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf ->
  labels = repeat HWfiIdle count ++ [HWfiWake] ->
  csr_mcycle (hart_csr hf) =
    if bv_bit (csr_mcountinhibit (hart_csr h)) 0%N then csr_mcycle (hart_csr h)
    else bv_add_Z (csr_mcycle (hart_csr h)) (Z.of_nat (S count)).
Proof.
  intros Hschedule Hlabels.
  destruct (scalar_exact_board_source_wfi_wake_counters
    _ _ _ _ _ _ _ count Hschedule Hlabels) as (_ & _ & Hcycle).
  rewrite Hcycle.
  destruct (bv_bit (csr_mcountinhibit (hart_csr h)) 0%N).
  - exact (scalar_wfi_cycle_iter (S count) true (csr_mcycle (hart_csr h))).
  - exact (scalar_wfi_cycle_iter (S count) false (csr_mcycle (hart_csr h))).
Qed.

Lemma scalar_exact_board_source_wfi_idle_endpoint `{FloatOps}
    ram_size sys h inputs labels sysf hf :
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf ->
  forall count, labels = repeat HWfiIdle count ->
    hf = Nat.iter count tick_waiting_hart h.
Proof.
  induction 1 as [sys h | sys h step_no outcome next h' inputs labels sysf hf
    Hwaiting Hmacro Hendpoint Hsource Htail IH]; intros count Hshape.
  - destruct count; [reflexivity|discriminate].
  - destruct count as [|count]; [discriminate|].
    change (outcome :: labels = HWfiIdle :: repeat HWfiIdle count) in Hshape.
    assert (Hlabels : labels = repeat HWfiIdle count) by congruence.
    assert (Hidle : outcome = HWfiIdle) by congruence.
    subst outcome.
    set (board := sail_rva20s64_board_config ram_size).
    set (irqs := derive_irqs board sys 0).
    set (mtime := clint_mtime (sys_clint sys)).
    assert (Hexit : irq_exit_wfi irqs = false) by reflexivity.
    destruct (scalar_waiting_source_unique
      (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      (board_to_platform_cfg board 0) irqs mtime h (sys_ram sys) _ _ _ Hwaiting Hexit Hmacro)
      as (Houtcome & Hhart & _).
    injection Houtcome as Houtcome.
    unfold waiting_wfi_outcome in Houtcome.
    unfold step_waiting_wfi in Hhart.
    rewrite Hexit in Houtcome, Hhart.
    destruct (bool_decide (pending_interrupts (hart_csr h) irqs mtime <> Z_to_bv 64 0));
      [discriminate|].
    specialize (IH count Hlabels). rewrite Hhart in IH.
    now rewrite Nat.iter_succ_r.
Qed.
