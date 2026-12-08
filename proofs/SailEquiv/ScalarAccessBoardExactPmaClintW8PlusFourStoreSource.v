(** * Source CLINT doubleword stores split at a four-byte offset *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  AmoEquiv_Op ClintEquiv_TimerW4Store ScalarAccessExecuteStore ScalarAccessBoardExactPmaTimerLoad
  ScalarAccessBoardExactPmaClintWordStore ScalarAccessBoardExactPmaBareDeviceStoreWidth
  ScalarAccessBoardExactPmaClintW8PlusFourLoadSource ScalarAccessBoardExactPmaBareLoadDenial.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Definition scalar_clint_w8_plus_four_timer_compare timer : bool :=
  match timer with ScalarClintMtime => false | ScalarClintMtimecmp0 => true end.

Definition scalar_clint_w8_plus_four_store_prefix_txn target (source : word64) : BusTxn :=
  (BusStore (scalar_clint_w8_plus_four_load_addr target) W4
    (le_bytes_to_word64 (firstn 4 (word_to_le_bytes W8 source))), BusOk (Z_to_bv 64 0)).

Definition scalar_clint_w8_plus_four_store_fault_txn target (source : word64) : BusTxn :=
  let bytes := word_to_le_bytes W8 source in
  let fault_bytes :=
    match target with Some _ => firstn 4 (skipn 4 bytes) | None => firstn 4 bytes end in
  (BusStore (scalar_clint_w8_plus_four_fault_addr target) W4
    (le_bytes_to_word64 fault_bytes), BusFault).

Definition scalar_clint_w8_plus_four_store_txns target source : list BusTxn :=
  let terminal := scalar_clint_w8_plus_four_store_fault_txn target source in
  match target with
  | Some _ => [scalar_clint_w8_plus_four_store_prefix_txn target source; terminal]
  | None => [terminal]
  end.

Definition scalar_clint_w8_plus_four_store_sys target sys (source : word64) : SysState :=
  match target with
  | Some timer =>
      scalar_source_write_clint_timer_word (scalar_clint_w8_plus_four_timer_compare timer)
        true sys (scalar_store_payload W4 source)
  | None => sys
  end.

Lemma scalar_clint_w8_plus_four_store_prefix_agrees timer source :
  scalar_clint_w8_plus_four_store_prefix_txn (Some timer) source =
    scalar_source_clint_timer_word_store_txn (scalar_clint_w8_plus_four_timer_compare timer)
      true (scalar_store_payload W4 source).
Proof.
  rewrite <- scalar_source_clint_timer_word_store_txn_agrees.
  destruct timer; reflexivity.
Qed.

Lemma scalar_clint_w8_plus_four_store_pma target :
  pma_check_range cfg (scalar_clint_w8_plus_four_load_addr target) 8 AccStore false false =
    Some pma_mmio_attrs.
Proof. destruct target as [[|]|]; reflexivity. Qed.

Local Lemma scalar_clint_w8_plus_four_timer_source_store st compare high (data : word32) :
  sail_clint_transaction 0x02000000 0xC0000
    (BusStore (sail_clint_timer_word_store_pa compare high) W4 (zext64 data)) st =
  (BusOk (Z_to_bv 64 0),
    sail_clint_timer_word_store_state compare high st (bv_extract 0 32 (zext64 data))).
Proof. destruct compare, high; reflexivity. Qed.

Theorem scalar_exact_board_clint_w8_plus_four_source_store_fault target (source : word64) cs priv tlb sys :
  let pa := scalar_clint_w8_plus_four_load_addr target in
  let fault := scalar_clint_w8_plus_four_fault_addr target in
  let txns := scalar_clint_w8_plus_four_store_txns target source in
  let written := scalar_clint_w8_plus_four_store_sys target sys source in
  let eff := effective_priv cs priv AccStore in
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = true ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8 (word_to_le_bytes W8 source)
    txns (StoreFault ExcStoreAccessFault fault [] tlb) /\
  bus_txns_step (bus_route_step board (MasterHart 0)) txns sys written.
Proof.
  intros pa fault txns written eff Hbare Hallow Hafter. split.
  - assert (Halign : is_aligned pa W8 = false).
    { unfold pa. destruct target as [[|]|]; reflexivity. }
    assert (Hshape : scalar_physical_checks cs eff AccStore pa 8%nat pma_mmio_attrs =
      [(pa, W4, pmp_check (csr_pmp cs) eff pa W4 AccStore);
       (bv_add_Z pa 4, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore)]).
    { unfold pa. destruct target as [[|]|]; reflexivity. }
    unfold store_scalar_using. rewrite Halign.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) pa W8)
      (word_to_le_bytes W8 source) txns (StoreFault ExcStoreAccessFault fault [] tlb)).
    rewrite Hbare.
    assert (Hsource : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(pa, 8%nat)]
      (word_to_le_bytes W8 source) ([] ++ txns)
      (StoreFault ExcStoreAccessFault (scalar_fault_address pa pa fault) [] tlb)).
    { eapply ScalarWriteRangesBusFault with (pa := pa) (attrs := pma_mmio_attrs)
        (ts1 := []) (ts2 := txns).
      - now apply TransDirect_Bare.
      - exact (scalar_clint_w8_plus_four_store_pma target).
      - cbv zeta. fold eff. rewrite Hshape, Hallow, Hafter. reflexivity.
      - cbv zeta. fold eff. rewrite Hshape, Hallow, Hafter.
        exists (Some fault), txns. split; [|split; reflexivity].
        replace (firstn 8 (word_to_le_bytes W8 source)) with (word_to_le_bytes W8 source).
        + destruct target as [timer|].
          * apply ScalarWriteIoNext, ScalarWriteIoFault.
          * apply ScalarWriteIoFault.
        + symmetry. apply firstn_all2. rewrite length_word_to_le_bytes. reflexivity. }
    now rewrite scalar_bare_load_chunk_fault_address in Hsource.
  - destruct target as [timer|].
    + unfold txns, scalar_clint_w8_plus_four_store_txns. rewrite scalar_clint_w8_plus_four_store_prefix_agrees.
      destruct sys. econstructor.
      * eapply Route_CLINT.
        -- destruct timer; reflexivity.
        -- cbn [scalar_source_clint_timer_word_store_txn fst snd clint_profile_step board
             sail_rva20s64_board_config vb_clint_profile vb_clint_base vb_clint_size vb_num_harts].
           rewrite scalar_clint_w8_plus_four_timer_source_store.
           unfold zext64. now rewrite bv_extract_zero_extend32.
      * econstructor; [eapply Route_CLINT; destruct timer; reflexivity|constructor].
    + destruct sys. econstructor; [eapply Route_CLINT; reflexivity|constructor].
Qed.
