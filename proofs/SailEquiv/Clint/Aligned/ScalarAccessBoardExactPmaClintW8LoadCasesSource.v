(** * Complete source load cases for an in-window CLINT W8 split into W4 *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintW8WordSplitRoute
  ScalarAccessBoardExactPmaClintW8FirstPmpSource ScalarAccessBoardExactPmaClintW8FirstWordFaultSource
  ScalarAccessBoardExactPmaClintW8PlusFourLoadSource ScalarAccessBoardExactPmaClintW8SecondPmpSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_clint_w8_word_split_load_cases pa cs eff :
  let allowed addr := pmp_check (csr_pmp cs) eff addr W4 AccLoad in
  scalar_clint_window pa 8 ->
  scalar_uniform_width pa 8%nat = W4 ->
  allowed pa = false \/
  (allowed pa = true /\ scalar_clint_w8_first_word_fault pa) \/
  (exists timer, pa = scalar_clint_w8_plus_four_load_addr (Some timer) /\
    allowed pa = true /\ allowed (bv_add_Z pa 4) = false) \/
  (exists timer, pa = scalar_clint_w8_plus_four_load_addr (Some timer) /\
    allowed pa = true /\ allowed (bv_add_Z pa 4) = true).
Proof.
  intros allowed Hrange Hwidth.
  destruct (allowed pa) eqn:Hfirst.
  - right. destruct (proj2 (scalar_clint_w8_word_split_route pa Hrange Hwidth))
      as [(timer & Haddr & _) | (Hdecode & _)].
    + right. destruct (allowed (bv_add_Z pa 4)) eqn:Hsecond.
      * right. exists timer. exact (conj Haddr (conj eq_refl eq_refl)).
      * left. exists timer. exact (conj Haddr (conj eq_refl eq_refl)).
    + left. exact (conj eq_refl Hdecode).
  - left. exact eq_refl.
Qed.

Theorem scalar_exact_board_clint_w8_source_load_cases pa cs priv tlb sys :
  let eff := effective_priv cs priv AccLoad in
  let allowed addr := pmp_check (csr_pmp cs) eff addr W4 AccLoad in
  let second := bv_add_Z pa 4 in
  scalar_clint_window pa 8 ->
  scalar_uniform_width pa 8%nat = W4 ->
  translation_active cs eff = false ->
  exists fault txns,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8
      txns (LoadFault ExcLoadAccessFault fault tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) txns sys sys /\
    ((allowed pa = false /\ fault = pa /\ txns = []) \/
     (allowed pa = true /\ scalar_clint_w8_first_word_fault pa /\
       fault = pa /\ txns = [scalar_clint_window_load_fault_txn pa W4]) \/
     (exists timer, pa = scalar_clint_w8_plus_four_load_addr (Some timer) /\
       allowed pa = true /\ fault = second /\
       ((allowed second = false /\ txns =
         [scalar_clint_word_load_txn (scalar_clint_w8_timer_high_word timer) (sys_clint sys)]) \/
        (allowed second = true /\ txns =
         scalar_clint_w8_plus_four_load_txns (Some timer) (sys_clint sys))))).
Proof.
  intros eff allowed second Hrange Hwidth Hbare.
  destruct (scalar_clint_w8_word_split_load_cases pa cs eff Hrange Hwidth)
    as [Hdeny | [(Hfirst & Hdecode) | [(timer & Haddr & Hfirst & Hsecond) |
      (timer & Haddr & Hfirst & Hsecond)]]].
  - pose proof (scalar_exact_board_clint_w8_source_load_first_pmp_fault
      pa cs priv tlb Hrange Hwidth Hbare Hdeny) as Hload.
    exists pa, []. split; [exact Hload|].
    split; [constructor|]. left. exact (conj Hdeny (conj eq_refl eq_refl)).
  - destruct (scalar_exact_board_clint_w8_first_word_source_load_fault pa cs priv tlb sys
      Hdecode Hbare Hfirst) as (Hload & Hbus).
    exists pa, [scalar_clint_window_load_fault_txn pa W4].
    split; [exact Hload|]. split; [exact Hbus|].
    right. left. exact (conj Hfirst (conj Hdecode (conj eq_refl eq_refl))).
  - unfold second. subst pa.
    set (pa := scalar_clint_w8_plus_four_load_addr (Some timer)).
    set (txns := [scalar_clint_word_load_txn (scalar_clint_w8_timer_high_word timer)
      (sys_clint sys)]).
    destruct (scalar_exact_board_clint_w8_plus_four_source_load_second_pmp_fault timer cs priv tlb sys
      Hbare Hfirst Hsecond) as (Hload & Hbus).
    exists (bv_add_Z pa 4), txns. split; [exact Hload|]. split; [exact Hbus|].
    right. right. exists timer. split; [reflexivity|]. split; [exact Hfirst|].
    split; [reflexivity|]. left. exact (conj Hsecond eq_refl).
  - unfold second. subst pa.
    set (pa := scalar_clint_w8_plus_four_load_addr (Some timer)).
    set (txns := scalar_clint_w8_plus_four_load_txns (Some timer) (sys_clint sys)).
    destruct (scalar_exact_board_clint_w8_plus_four_source_load_fault (Some timer) cs priv tlb sys
      Hbare Hfirst Hsecond) as (Hload & Hbus).
    exists (bv_add_Z pa 4), txns. split; [exact Hload|]. split; [exact Hbus|].
    right. right. exists timer. split; [reflexivity|]. split; [exact Hfirst|].
    split; [reflexivity|]. right. exact (conj Hsecond eq_refl).
Qed.
