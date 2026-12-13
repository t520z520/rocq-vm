(** * Translated singleton store ranges split into two CLINT word fragments *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClintWordWindowRoute
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintSplitWindowSource
  ScalarAccessBoardExactPmaBareLoadDenial.

From RocqVMProofs.SailEquiv Require Import RamChunks MemComposition
  ScalarAccessBoardExactPmaClintW8FirstWordFaultSource
  ScalarAccessBoardExactPmaClintW8PlusFourStoreSource ScalarAccessBoardExactPmaClintW8PlusFourLoadSource
  ScalarAccessBoardExactPmaClintWordStore ScalarAccessExecuteStore ClintEquiv_TimerW4Store
  AmoEquiv_Op ScalarAccessBoardExactPmaClintW8WordSplitRoute.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Local Lemma translated_w8_split_add_zero (va : vaddr) : bv_add_Z va 0 = va.
Proof.
  apply bv_eq. rewrite bv_add_Z_unsigned, Z.add_0_r.
  apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Theorem scalar_exact_board_clint_translated_w8_split_store_pmp_denied
    va pa (source : word64) cs priv tlb tlb' walk :
  let eff := effective_priv cs priv AccStore in
  let first := pmp_check (csr_pmp cs) eff pa W4 AccStore in
  let second := pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore in
  let fault := if first then bv_add_Z pa 4 else pa in
  scalar_clint_window pa 8 ->
  scalar_uniform_width pa 8%nat = W4 ->
  is_aligned va W8 = false ->
  scalar_virtual_ranges (translation_active cs eff) va W8 = [(va, 8%nat)] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  first = false \/ second = false ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
    walk (StoreFault ExcStoreAccessFault (scalar_fault_address va pa fault) [] tlb').
Proof.
  intros eff first second fault Hrange Hwidth Hva Hplan Htranslation Hdeny.
  unfold store_scalar_using. rewrite Hva.
  change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va W8)
    (word_to_le_bytes W8 source) walk
    (StoreFault ExcStoreAccessFault (scalar_fault_address va pa fault) [] tlb')).
  rewrite Hplan.
  eapply ScalarWriteRangesPmpFault with (pa := pa) (attrs := pma_mmio_attrs).
  - exact Htranslation.
  - apply scalar_clint_window_pma; [lia | exact Hrange | now right].
  - cbv zeta. fold eff.
    rewrite scalar_clint_w8_word_split_checks by exact Hwidth.
    fold first second. unfold fault.
    destruct first; [|reflexivity].
    destruct Hdeny as [Hfalse | Hsecond]; [discriminate|].
    now rewrite Hsecond.
Qed.

Theorem scalar_exact_board_clint_translated_w8_split_store_first_device_rejected
    va pa (source : word64) cs priv tlb tlb' walk sys sys_walk :
  let eff := effective_priv cs priv AccStore in
  let txn := scalar_clint_window_store_fault_txn pa W4 source in
  scalar_clint_w8_first_word_fault pa ->
  is_aligned va W8 = false ->
  scalar_virtual_ranges (translation_active cs eff) va W8 = [(va, 8%nat)] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys_walk ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = true ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
    (walk ++ [txn]) (StoreFault ExcStoreAccessFault va [] tlb') /\
  bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ [txn]) sys sys_walk.
Proof.
  intros eff txn Hscope Hva Hplan Htranslation Hwalk Hfirst Hsecond.
  pose proof Hscope as (Hrange & Halign & Hwidth & _).
  assert (Hchecks : scalar_physical_checks cs eff AccStore pa 8%nat pma_mmio_attrs =
      [(pa, W4, true); (bv_add_Z pa 4, W4, true)]).
  { now rewrite scalar_clint_w8_word_split_checks, Hfirst, Hsecond. }
  split.
  - unfold store_scalar_using. rewrite Hva.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va W8)
      (word_to_le_bytes W8 source) (walk ++ [txn]) (StoreFault ExcStoreAccessFault va [] tlb')).
    rewrite Hplan.
    assert (Hsource : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      [(va, 8%nat)] (word_to_le_bytes W8 source) (walk ++ [txn])
      (StoreFault ExcStoreAccessFault (scalar_fault_address va pa pa) [] tlb')).
    { eapply ScalarWriteRangesBusFault with (pa := pa) (attrs := pma_mmio_attrs)
        (ts1 := walk) (ts2 := [txn]).
      - exact Htranslation.
      - apply scalar_clint_window_pma; [lia | exact Hrange | now right].
      - cbv zeta. fold eff. now rewrite Hchecks.
      - cbv zeta. fold eff. rewrite Hchecks.
        exists (Some pa), [txn]. split; [|split; reflexivity].
        replace (firstn 8 (word_to_le_bytes W8 source)) with (word_to_le_bytes W8 source)
          by (symmetry; apply firstn_all2; rewrite length_word_to_le_bytes; reflexivity).
        unfold txn, scalar_clint_window_store_fault_txn.
        apply ScalarWriteIoFault. }
    unfold scalar_fault_address in Hsource. now rewrite Z.sub_diag, translated_w8_split_add_zero in Hsource.
  - eapply bus_txns_step_append; [exact Hwalk|].
    destruct Hscope as ([Hlow Hhigh] & _ & _ & Hreject).
    destruct sys_walk as [harts rom ram clint plic uart blk sig].
    destruct (scalar_clint_word_window_rejected_transactions pa clint
      (le_bytes_to_word64 (word_to_le_bytes W4 source)) RData
      ltac:(lia) ltac:(lia) Hreject) as [_ Hstore].
    econstructor; [eapply Route_CLINT|constructor].
    + change (range_contains 0x02000000 0xC0000 pa W4 = true).
      apply bool_decide_true.
      change (0x02000000 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0x020C0000).
      lia.
    + exact Hstore.
Qed.

Local Lemma scalar_clint_w8_plus_four_timer_source_store st compare high (data : word32) :
  sail_clint_transaction 0x02000000 0xC0000
    (BusStore (sail_clint_timer_word_store_pa compare high) W4 (zext64 data)) st =
  (BusOk (Z_to_bv 64 0),
    sail_clint_timer_word_store_state compare high st (bv_extract 0 32 (zext64 data))).
Proof. destruct compare, high; reflexivity. Qed.

Theorem scalar_exact_board_clint_translated_w8_split_store_second_device_rejected
    target va (source : word64) cs priv tlb tlb' walk sys sys_walk :
  let pa := scalar_clint_w8_plus_four_load_addr target in
  let fault := scalar_clint_w8_plus_four_fault_addr target in
  let txns := scalar_clint_w8_plus_four_store_txns target source in
  let written := scalar_clint_w8_plus_four_store_sys target sys_walk source in
  let eff := effective_priv cs priv AccStore in
  is_aligned va W8 = false ->
  scalar_virtual_ranges (translation_active cs eff) va W8 = [(va, 8%nat)] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys_walk ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = true ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
    (walk ++ txns) (StoreFault ExcStoreAccessFault (scalar_fault_address va pa fault) [] tlb') /\
  bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ txns) sys written.
Proof.
  intros pa fault txns written eff Hva Hplan Htranslation Hwalk Hallow Hafter. split.
  - assert (Hshape : scalar_physical_checks cs eff AccStore pa 8%nat pma_mmio_attrs =
      [(pa, W4, pmp_check (csr_pmp cs) eff pa W4 AccStore);
       (bv_add_Z pa 4, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore)]).
    { unfold pa. destruct target as [[|]|]; reflexivity. }
    unfold store_scalar_using. rewrite Hva.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va W8)
      (word_to_le_bytes W8 source) (walk ++ txns)
      (StoreFault ExcStoreAccessFault (scalar_fault_address va pa fault) [] tlb')).
    rewrite Hplan.
    eapply ScalarWriteRangesBusFault with (pa := pa) (attrs := pma_mmio_attrs)
      (ts1 := walk) (ts2 := txns).
    + exact Htranslation.
    + exact (scalar_clint_w8_plus_four_store_pma target).
    + cbv zeta. fold eff. rewrite Hshape, Hallow, Hafter. reflexivity.
    + cbv zeta. fold eff. rewrite Hshape, Hallow, Hafter.
        exists (Some fault), txns. split; [|split; reflexivity].
        replace (firstn 8 (word_to_le_bytes W8 source)) with (word_to_le_bytes W8 source).
        * destruct target as [timer|].
          -- apply ScalarWriteIoNext, ScalarWriteIoFault.
          -- apply ScalarWriteIoFault.
        * symmetry. apply firstn_all2. rewrite length_word_to_le_bytes. reflexivity.
  - eapply bus_txns_step_append; [exact Hwalk|].
    destruct target as [timer|].
    + unfold txns, scalar_clint_w8_plus_four_store_txns. rewrite scalar_clint_w8_plus_four_store_prefix_agrees.
      destruct sys_walk. econstructor.
      * eapply Route_CLINT.
        -- destruct timer; reflexivity.
        -- cbn [scalar_source_clint_timer_word_store_txn fst snd clint_profile_step board
             sail_rva20s64_board_config vb_clint_profile vb_clint_base vb_clint_size vb_num_harts].
           rewrite scalar_clint_w8_plus_four_timer_source_store.
           unfold zext64. now rewrite bv_extract_zero_extend32.
      * econstructor; [eapply Route_CLINT; destruct timer; reflexivity|constructor].
    + destruct sys_walk. econstructor; [eapply Route_CLINT; reflexivity|constructor].
Qed.


Theorem scalar_exact_board_clint_translated_w8_split_store_fault va pa
    (source : word64) cs priv tlb tlb' walk sys sys_walk :
  let eff := effective_priv cs priv AccStore in
  scalar_clint_window pa 8 ->
  scalar_uniform_width pa 8%nat = W4 ->
  is_aligned va W8 = false ->
  scalar_virtual_ranges (translation_active cs eff) va W8 = [(va, 8%nat)] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys_walk ->
  exists fault suffix sys',
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
      (walk ++ suffix) (StoreFault ExcStoreAccessFault fault [] tlb') /\
    bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ suffix) sys sys'.
Proof.
  intros eff Hrange Hwidth Hva Hplan Htranslation Hwalk.
  destruct (pmp_check (csr_pmp cs) eff pa W4 AccStore) eqn:Hfirst.
  - destruct (pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore) eqn:Hsecond.
    + destruct (scalar_clint_w8_word_split_route pa Hrange Hwidth)
        as (_ & [(timer & -> & _) | (Hreject & _)]).
      * set (target := Some timer).
        exists (scalar_fault_address va (scalar_clint_w8_plus_four_load_addr target)
            (scalar_clint_w8_plus_four_fault_addr target)),
          (scalar_clint_w8_plus_four_store_txns target source),
          (scalar_clint_w8_plus_four_store_sys target sys_walk source).
        exact (scalar_exact_board_clint_translated_w8_split_store_second_device_rejected
          target va source cs priv tlb tlb' walk sys sys_walk Hva Hplan Htranslation Hwalk Hfirst Hsecond).
      * exists va, [scalar_clint_window_store_fault_txn pa W4 source], sys_walk.
        exact (scalar_exact_board_clint_translated_w8_split_store_first_device_rejected
          va pa source cs priv tlb tlb' walk sys sys_walk Hreject Hva Hplan Htranslation Hwalk Hfirst Hsecond).
    + exists (scalar_fault_address va pa (bv_add_Z pa 4)), [], sys_walk.
      rewrite app_nil_r. split; [|exact Hwalk].
      pose proof (scalar_exact_board_clint_translated_w8_split_store_pmp_denied
        va pa source cs priv tlb tlb' walk Hrange Hwidth Hva Hplan Htranslation (or_intror Hsecond)) as Hstore.
      cbv beta iota zeta in Hstore. fold eff in Hstore.
      now rewrite Hfirst in Hstore.
  - exists (scalar_fault_address va pa pa), [], sys_walk.
    rewrite app_nil_r. split; [|exact Hwalk].
    pose proof (scalar_exact_board_clint_translated_w8_split_store_pmp_denied
      va pa source cs priv tlb tlb' walk Hrange Hwidth Hva Hplan Htranslation (or_introl Hfirst)) as Hstore.
    cbv beta iota zeta in Hstore. fold eff in Hstore.
    now rewrite Hfirst in Hstore.
Qed.
