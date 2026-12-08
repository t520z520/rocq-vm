(** * Paged CLINT loads split into two physical words within one virtual page *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import RamChunks
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintW8FirstWordFaultSource
  ScalarAccessBoardExactPmaClintW8PlusFourLoadSource
  ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintW8LoadCasesSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_w8_split_load_fault
    va pa cs priv tlb tlb' walk sys sys' :
  let eff := effective_priv cs priv AccLoad in
  let allowed addr := pmp_check (csr_pmp cs) eff addr W4 AccLoad in
  let second := bv_add_Z pa 4 in
  scalar_clint_window pa 8 ->
  scalar_uniform_width pa 8%nat = W4 ->
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 8%nat)] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys' ->
  exists fault suffix,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (walk ++ suffix)
      (LoadFault ExcLoadAccessFault (scalar_fault_address va pa fault) tlb') /\
    bus_txns_step bus suffix sys' sys' /\
    bus_txns_step bus (walk ++ suffix) sys sys' /\
    ((allowed pa = false /\ fault = pa /\ suffix = []) \/
     (allowed pa = true /\ scalar_clint_w8_first_word_fault pa /\
        fault = pa /\ suffix = [scalar_clint_window_load_fault_txn pa W4]) \/
     (exists timer, pa = scalar_clint_w8_plus_four_load_addr (Some timer) /\
        allowed pa = true /\ fault = second /\
        ((allowed second = false /\ suffix =
          [scalar_clint_word_load_txn (scalar_clint_w8_timer_high_word timer) (sys_clint sys')]) \/
         (allowed second = true /\ suffix =
          scalar_clint_w8_plus_four_load_txns (Some timer) (sys_clint sys'))))).
Proof.
  intros eff allowed second Hwindow Hwidth Hva Hactive Hplan Htranslate Hwalk.
  assert (Hfinish : forall fault suffix,
    scalar_read_chunks [] [(pa, W4, allowed pa); (second, W4, allowed second)] suffix (inr fault) ->
    bus_txns_step bus suffix sys' sys' ->
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (walk ++ suffix)
      (LoadFault ExcLoadAccessFault (scalar_fault_address va pa fault) tlb') /\
    bus_txns_step bus suffix sys' sys' /\
    bus_txns_step bus (walk ++ suffix) sys sys').
  { intros fault suffix Hchunks Hsuffix.
    split; [|exact (conj Hsuffix (bus_txns_step_append _ _ _ _ _ _ Hwalk Hsuffix))].
    unfold load_scalar_using. rewrite Hva.
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va W8) (walk ++ suffix)
      (LoadFault ExcLoadAccessFault (scalar_fault_address va pa fault) tlb')).
    rewrite Hactive, Hplan.
    eapply ScalarReadRangesAccessFault with (pa := pa) (attrs := pma_mmio_attrs).
    - exact Htranslate.
    - apply scalar_clint_window_pma; [lia | exact Hwindow | now left].
    - now right.
    - rewrite scalar_clint_w8_word_split_checks by exact Hwidth. exact Hchunks. }
  destruct (scalar_clint_w8_word_split_load_cases pa cs eff Hwindow Hwidth)
    as [Hdeny | [(Hallow & Hreject) | [(timer & Hpa & Hallow & Hdeny) |
      (timer & Hpa & Hallow & Hallow_second)]]].
  - change (allowed pa = false) in Hdeny.
    exists pa, []. destruct (Hfinish pa [] ltac:(rewrite Hdeny; apply ScalarReadDenied)
      ltac:(constructor)) as (Hload & Htail & Hall).
    exact (conj Hload (conj Htail (conj Hall (or_introl (conj Hdeny (conj eq_refl eq_refl)))))).
  - change (allowed pa = true) in Hallow.
    set (tx := scalar_clint_window_load_fault_txn pa W4).
    exists pa, [tx].
    assert (Hrouted : bus_txns_step bus [tx] sys' sys').
    { exact (proj1 (ScalarAccessBoardExactPmaClintW8FirstWordFaultSource.scalar_clint_w8_first_word_fault_routes
        pa sys' (Z_to_bv 64 0) Hreject)). }
    destruct (Hfinish pa [tx] ltac:(rewrite Hallow; apply ScalarReadBusFault) Hrouted)
      as (Hload & Htail & Hall).
    split; [exact Hload|]. split; [exact Htail|]. split; [exact Hall|].
    right. left. exact (conj Hallow (conj Hreject (conj eq_refl eq_refl))).
  - change (allowed pa = true) in Hallow.
    change (allowed second = false) in Hdeny.
    set (tx := scalar_clint_word_load_txn (scalar_clint_w8_timer_high_word timer) (sys_clint sys')).
    exists second, [tx].
    assert (Hchunks : scalar_read_chunks [] [(pa, W4, allowed pa); (second, W4, allowed second)]
        [tx] (inr second)).
    { rewrite Hallow, Hdeny. unfold tx, scalar_clint_word_load_txn.
      rewrite scalar_clint_w8_timer_high_word_addr, <- Hpa.
      eapply ScalarReadNext with (result := inr second). apply ScalarReadDenied. }
    assert (Hrouted : bus_txns_step bus [tx] sys' sys').
    { unfold tx. destruct sys', timer.
      all: match goal with
           | |- bus_txns_step _ _ ?state _ => eapply BusTxns_Cons with (s1 := state)
           end.
      all: first [eapply Route_CLINT; reflexivity | apply BusTxns_Nil]. }
    destruct (Hfinish second [tx] Hchunks Hrouted) as (Hload & Htail & Hall).
    split; [exact Hload|]. split; [exact Htail|]. split; [exact Hall|].
    right. right. exists timer. split; [exact Hpa|]. split; [exact Hallow|].
    split; [reflexivity|]. left. exact (conj Hdeny eq_refl).
  - change (allowed pa = true) in Hallow.
    change (allowed second = true) in Hallow_second.
    set (suffix := scalar_clint_w8_plus_four_load_txns (Some timer) (sys_clint sys')).
    exists second, suffix.
    assert (Hchunks : scalar_read_chunks [] [(pa, W4, allowed pa); (second, W4, allowed second)]
        suffix (inr second)).
    { rewrite Hallow, Hallow_second.
      unfold suffix, scalar_clint_w8_plus_four_load_txns, scalar_clint_word_load_txn,
        scalar_clint_w8_plus_four_fault_txn, scalar_clint_w8_plus_four_fault_addr.
      rewrite scalar_clint_w8_timer_high_word_addr, <- Hpa.
      eapply ScalarReadNext with (result := inr second).
      change (scalar_read_chunks [] [(second, W4, true)]
        [(BusLoad second W4 RData, BusFault)] (inr second)).
      apply ScalarReadBusFault. }
    assert (Hrouted : bus_txns_step bus suffix sys' sys').
    { unfold suffix. destruct sys', timer.
      all: match goal with
           | |- bus_txns_step _ _ ?state _ => eapply BusTxns_Cons with (s1 := state)
           end.
      all: try solve [eapply Route_CLINT; reflexivity].
      all: match goal with
           | |- bus_txns_step _ _ ?state _ => eapply BusTxns_Cons with (s1 := state)
           end.
      all: first [eapply Route_CLINT; reflexivity | apply BusTxns_Nil]. }
    destruct (Hfinish second suffix Hchunks Hrouted) as (Hload & Htail & Hall).
    split; [exact Hload|]. split; [exact Htail|]. split; [exact Hall|].
    right. right. exists timer. split; [exact Hpa|]. split; [exact Hallow|].
    split; [reflexivity|]. right. exact (conj Hallow_second eq_refl).
Qed.
