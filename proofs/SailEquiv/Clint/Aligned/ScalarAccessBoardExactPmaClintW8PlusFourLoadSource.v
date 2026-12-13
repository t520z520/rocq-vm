(** * Source service of CLINT doubleword loads at a four-byte offset *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessBoardExactPmaTimerLoad ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaCompressedClintWideLoadData ScalarAccessBoardExactPmaBareLoadDenial.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Definition scalar_clint_w8_plus_four_load_addr target : paddr :=
  bv_add_Z (scalar_board_clint_w8_load_address target) 4.

Definition scalar_clint_w8_timer_high_word (timer : scalar_board_clint_timer_register) :=
  ScalarClintWordTimerHalf (match timer with ScalarClintMtime => false | ScalarClintMtimecmp0 => true end) true.

Definition scalar_clint_w8_plus_four_fault_addr target : paddr :=
  match target with
  | Some _ => bv_add_Z (scalar_clint_w8_plus_four_load_addr target) 4
  | None => scalar_clint_w8_plus_four_load_addr target
  end.

Definition scalar_clint_w8_plus_four_fault_txn target : BusTxn :=
  (BusLoad (scalar_clint_w8_plus_four_fault_addr target) W4 RData, BusFault).

Definition scalar_clint_w8_plus_four_load_txns target st : list BusTxn :=
  match target with
  | Some timer =>
      [scalar_clint_word_load_txn (scalar_clint_w8_timer_high_word timer) st;
       scalar_clint_w8_plus_four_fault_txn target]
  | None => [scalar_clint_w8_plus_four_fault_txn target]
  end.

Lemma scalar_clint_w8_timer_high_word_addr timer :
  scalar_clint_word_address (scalar_clint_w8_timer_high_word timer) =
    scalar_clint_w8_plus_four_load_addr (Some timer).
Proof. destruct timer; reflexivity. Qed.

Theorem scalar_exact_board_clint_w8_plus_four_source_load_fault target cs priv tlb sys :
  let pa := scalar_clint_w8_plus_four_load_addr target in
  let fault := scalar_clint_w8_plus_four_fault_addr target in
  let txns := scalar_clint_w8_plus_four_load_txns target (sys_clint sys) in
  let eff := effective_priv cs priv AccLoad in
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  (match target with
   | Some _ => pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccLoad = true
   | None => True
   end) ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8
    txns (LoadFault ExcLoadAccessFault fault tlb) /\
  bus_txns_step (bus_route_step board (MasterHart 0)) txns sys sys.
Proof.
  intros pa fault txns eff Hbare Hallow Hafter. split.
  - assert (Halign : is_aligned pa W8 = false).
    { unfold pa. destruct target as [[|]|]; reflexivity. }
    assert (Hpma : pma_check_range cfg pa 8 AccLoad false false = Some pma_mmio_attrs).
    { unfold pa. destruct target as [[|]|]; reflexivity. }
    unfold load_scalar_using. rewrite Halign.
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) pa W8) txns
      (LoadFault ExcLoadAccessFault fault tlb)).
    rewrite Hbare.
    assert (Hsource : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(pa, 8%nat)]
      ([] ++ txns) (LoadFault ExcLoadAccessFault (scalar_fault_address pa pa fault) tlb)).
    { eapply ScalarReadRangesAccessFault with (pa := pa) (attrs := pma_mmio_attrs)
        (ts1 := []) (ts2 := txns).
      - now apply TransDirect_Bare.
      - exact Hpma.
      - now right.
      - assert (Hshape : scalar_physical_checks cs eff AccLoad pa 8%nat pma_mmio_attrs =
          [(pa, W4, pmp_check (csr_pmp cs) eff pa W4 AccLoad);
           (bv_add_Z pa 4, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccLoad)]).
        { unfold pa. destruct target as [[|]|]; reflexivity. }
        change (scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa 8%nat pma_mmio_attrs)
          txns (inr fault)).
        rewrite Hshape, Hallow.
        destruct target as [timer |].
        + change (pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccLoad = true) in Hafter.
          rewrite Hafter.
          unfold txns, scalar_clint_w8_plus_four_load_txns, scalar_clint_word_load_txn.
          rewrite scalar_clint_w8_timer_high_word_addr.
          eapply ScalarReadNext with (result := inr fault). apply ScalarReadBusFault.
        + apply ScalarReadBusFault. }
    now rewrite scalar_bare_load_chunk_fault_address in Hsource.
  - destruct target as [timer|]; destruct sys.
    + destruct timer.
      all: econstructor; [eapply Route_CLINT; reflexivity|].
      all: econstructor; [eapply Route_CLINT; reflexivity|constructor].
    + econstructor; [eapply Route_CLINT; reflexivity|constructor].
Qed.
