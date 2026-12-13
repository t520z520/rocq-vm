(** * First rejected byte or halfword of a misaligned CLINT doubleword load *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessBoardExactPmaCompressedClintWideLoadData
  ScalarAccessBoardExactPmaClintWordMisalignedLoadData ScalarAccessBoardExactPmaBareLoadDenial.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Definition scalar_clint_w8_subword_load_addr target (upper : bool) offset : paddr :=
  let displacement :=
    match offset with
    | ScalarClintWordPlusTwo => 2
    | ScalarClintWordOddOffset plus_three => if plus_three then 3 else 1
    end in
  bv_add_Z (scalar_board_clint_w8_load_address target)
    ((if upper then 4 else 0) + displacement).

Definition scalar_clint_w8_subword_load_fault_txn target upper offset : BusTxn :=
  (BusLoad (scalar_clint_w8_subword_load_addr target upper offset)
    (scalar_clint_word_misaligned_chunk_width offset) RData, BusFault).

Local Ltac destruct_route target upper offset :=
  destruct upper; destruct offset as [|plus_three]; try destruct plus_three;
  destruct target as [timer|]; try destruct timer.

Lemma scalar_clint_w8_subword_load_unaligned target upper offset :
  is_aligned (scalar_clint_w8_subword_load_addr target upper offset) W8 = false.
Proof. destruct_route target upper offset; reflexivity. Qed.

Lemma scalar_clint_w8_subword_load_pma target upper offset :
  pma_check_range cfg (scalar_clint_w8_subword_load_addr target upper offset) 8 AccLoad false false =
    Some pma_mmio_attrs.
Proof. destruct_route target upper offset; reflexivity. Qed.

Theorem scalar_exact_board_clint_w8_subword_source_load_fault target upper offset cs priv tlb sys :
  let pa := scalar_clint_w8_subword_load_addr target upper offset in
  let txn := scalar_clint_w8_subword_load_fault_txn target upper offset in
  let w := scalar_clint_word_misaligned_chunk_width offset in
  let eff := effective_priv cs priv AccLoad in
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8
    [txn] (LoadFault ExcLoadAccessFault pa tlb) /\
  bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys.
Proof.
  intros pa txn w eff Hbare Hallow. split.
  - assert (Halign : is_aligned pa W8 = false).
    { exact (scalar_clint_w8_subword_load_unaligned target upper offset). }
    unfold load_scalar_using. rewrite Halign.
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) pa W8)
      [txn] (LoadFault ExcLoadAccessFault pa tlb)).
    rewrite Hbare.
    assert (Hsource : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(pa, 8%nat)]
      ([] ++ [txn]) (LoadFault ExcLoadAccessFault (scalar_fault_address pa pa pa) tlb)).
    { eapply ScalarReadRangesAccessFault with (pa := pa) (attrs := pma_mmio_attrs)
        (ts1 := []) (ts2 := [txn]).
      - now apply TransDirect_Bare.
      - exact (scalar_clint_w8_subword_load_pma target upper offset).
      - now right.
      - assert (Hshape : exists rest,
          scalar_physical_checks cs eff AccLoad pa 8%nat pma_mmio_attrs =
            (pa, w, pmp_check (csr_pmp cs) eff pa w AccLoad) :: rest).
        { unfold pa, w. destruct_route target upper offset; eexists; reflexivity. }
        destruct Hshape as (rest & Hchecks).
        change (scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa 8%nat pma_mmio_attrs)
          [txn] (inr pa)).
        rewrite Hchecks, Hallow. apply ScalarReadBusFault. }
    now rewrite scalar_bare_load_chunk_fault_address in Hsource.
  - destruct_route target upper offset; destruct sys.
    all: econstructor; [eapply Route_CLINT; reflexivity|constructor].
Qed.
