(** * A misaligned translated doubleword serves the SIG platform word before faulting *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import RamChunks BoardMmioTrace
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Definition scalar_sig_platform_split_high_pa : paddr := Z_to_bv 64 (sail_sig_base + 8).

Definition scalar_sig_platform_split_load_suffix (permitted : bool) : list BusTxn :=
  scalar_sig_platform_load_txn ::
  (if permitted then [(BusLoad scalar_sig_platform_split_high_pa W4 RData, BusFault)]
   else []).

Theorem scalar_exact_board_translated_sig_platform_split_load_source
    va cs priv tlb tlb' walk sys sys' :
  let pa := scalar_sig_platform_load_pa in
  let high := scalar_sig_platform_split_high_pa in
  let eff := effective_priv cs priv AccLoad in
  let suffix := scalar_sig_platform_split_load_suffix (pmp_check (csr_pmp cs) eff high W4 AccLoad) in
  is_aligned va W8 = false ->
  scalar_virtual_ranges (translation_active cs eff) va W8 = [(va, 8%nat)] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  bus_txns_step bus walk sys sys' ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
    (walk ++ suffix) (LoadFault ExcLoadAccessFault (bv_add_Z va 4) tlb') /\
  bus_txns_step bus (walk ++ suffix) sys sys' /\
  board_mmio_trace board suffix = suffix.
Proof.
  intros pa high eff suffix Halign Hplan Hwalk Hallow Hbus.
  assert (Haddress : scalar_fault_address va pa high = bv_add_Z va 4) by reflexivity.
  assert (Hchunks : scalar_physical_checks cs eff AccLoad pa 8%nat pma_mmio_attrs =
    [(pa, W4, pmp_check (csr_pmp cs) eff pa W4 AccLoad);
     (high, W4, pmp_check (csr_pmp cs) eff high W4 AccLoad)]) by reflexivity.
  assert (Hdata : scalar_read_chunks []
    (scalar_physical_checks cs eff AccLoad pa 8%nat pma_mmio_attrs) suffix (inr high)).
  { rewrite Hchunks, Hallow.
    unfold suffix, scalar_sig_platform_split_load_suffix, scalar_sig_platform_load_txn.
    destruct (pmp_check (csr_pmp cs) eff high W4 AccLoad).
    - eapply ScalarReadNext with (result := inr high). apply ScalarReadBusFault.
    - eapply ScalarReadNext with (result := inr high). apply ScalarReadDenied. }
  split.
  - unfold load_scalar_using. rewrite Halign.
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va W8)
      (walk ++ suffix) (LoadFault ExcLoadAccessFault (bv_add_Z va 4) tlb')).
    rewrite Hplan, <- Haddress.
    eapply ScalarReadRangesAccessFault with (pa := pa) (attrs := pma_mmio_attrs)
      (ts1 := walk) (ts2 := suffix).
    + exact Hwalk.
    + reflexivity.
    + now right.
    + exact Hdata.
  - unfold suffix. destruct (pmp_check (csr_pmp cs) eff high W4 AccLoad).
    all: split; [|reflexivity].
    all: eapply bus_txns_step_append; [exact Hbus|].
    all: destruct sys'.
    all: econstructor; [eapply Route_SailSig; reflexivity|].
    + econstructor; [eapply Route_SailSig; reflexivity|constructor].
    + constructor.
Qed.
