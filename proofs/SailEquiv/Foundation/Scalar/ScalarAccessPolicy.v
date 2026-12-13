(** * Early faults in the Sail board's scalar access policy *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.

Import ListNotations.

Section BareScalarFault.
  Context (cfg : PlatformConfig) (cs : CsrState) (priv : PrivilegeMode).
  Context (tlb : TlbState) (sbuf : list StoreBufEntry) (va : vaddr) (w : AccessWidth).
  Context (Hpolicy : cfg_sail_scalar_access cfg = true).
  Context (Hmisaligned : is_aligned va w = false).

  Theorem bare_scalar_load_pma_fault :
    translation_active cs (effective_priv cs priv AccLoad) = false ->
    pma_check_range cfg va (width_bytes_Z w) AccLoad false false = None ->
    load_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w []
      (LoadFault ExcLoadAccessFault va tlb).
  Proof.
    intros Hbare Hpma.
    unfold load_scalar_using. rewrite Hpolicy, Hmisaligned. cbn [negb andb].
    rewrite Hbare. cbn [scalar_virtual_ranges].
    eapply ScalarReadRangesPmaFault.
    - apply TransDirect_Bare, Hbare.
    - exact Hpma.
  Qed.

  Theorem bare_scalar_store_pma_fault bytes :
    translation_active cs (effective_priv cs priv AccStore) = false ->
    pma_check_range cfg va (width_bytes_Z w) AccStore false false = None ->
    store_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w bytes []
      (StoreFault ExcStoreAccessFault va sbuf tlb).
  Proof.
    intros Hbare Hpma.
    unfold store_scalar_using. rewrite Hpolicy, Hmisaligned. cbn [negb andb].
    rewrite Hbare. cbn [scalar_virtual_ranges].
    eapply ScalarWriteRangesPmaFault.
    - apply TransDirect_Bare, Hbare.
    - exact Hpma.
  Qed.

  Theorem bare_scalar_store_denied_pmp_issues_no_writes attrs bytes fault :
    translation_active cs (effective_priv cs priv AccStore) = false ->
    pma_check_range cfg va (width_bytes_Z w) AccStore false false = Some attrs ->
    scalar_first_denied
      (scalar_physical_checks cs (effective_priv cs priv AccStore)
        AccStore va (width_bytes w) attrs) = Some fault ->
    store_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w bytes []
      (StoreFault ExcStoreAccessFault (scalar_fault_address va va fault) sbuf tlb).
  Proof.
    intros Hbare Hpma Hdenied.
    unfold store_scalar_using. rewrite Hpolicy, Hmisaligned. cbn [negb andb].
    rewrite Hbare. cbn [scalar_virtual_ranges].
    eapply ScalarWriteRangesPmpFault.
    - apply TransDirect_Bare, Hbare.
    - exact Hpma.
    - exact Hdenied.
  Qed.
End BareScalarFault.

Example sail_board_ram_edge_store_has_no_data_transactions :
  let cfg := board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0 in
  let addr := Z_to_bv 64 0xfffffffc in
  forall tlb bytes,
  store_scalar_using translate_addr_direct cfg init_csr_state PrivM [] tlb addr W8 bytes []
    (StoreFault ExcStoreAccessFault addr [] tlb).
Proof.
  cbv zeta. intros tlb bytes.
  apply bare_scalar_store_pma_fault; vm_compute; reflexivity.
Qed.

(** Store-buffer writes for the first range precede the second translation
    trace. This applies even when the first range aliases a PTE used by
    the second walk. *)
Theorem scalar_cross_page_store_preserves_first_fragment cfg cs priv tlb
    va va2 w len len2 bytes pa tlb1 attrs first_walk second_walk exc :
  cfg_sail_scalar_access cfg = true ->
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccStore)) va w =
    [(va, len); (va2, len2)] ->
  translate_addr_direct cfg cs tlb priv AccStore va first_walk (TransOk pa tlb1) ->
  pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied
    (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa len attrs) = None ->
  translate_addr_direct cfg cs tlb1 priv AccStore va2 second_walk (TransFault exc) ->
  let first_writes := scalar_drain_txns (sbuf_enqueue_bytes [] pa (firstn len bytes)) in
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes
    (first_walk ++ first_writes ++ second_walk) (StoreFault exc va2 [] tlb1).
Proof.
  intros Hpolicy Hmisaligned Hranges Hfirst Hpma Hram Hpmp Hsecond first_writes.
  unfold store_scalar_using. rewrite Hpolicy, Hmisaligned. cbn [negb andb].
  rewrite Hranges.
  change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    [(va, len); (va2, len2)] bytes (first_walk ++ [] ++ first_writes ++ second_walk)
    (StoreFault exc va2 [] tlb1)).
  eapply ScalarWriteRangesNext with
    (attrs := attrs) (sbuf' := sbuf_enqueue_bytes [] pa (firstn len bytes)).
  - exact Hfirst.
  - exact Hpma.
  - exact Hpmp.
  - unfold scalar_write_range. now rewrite Hram.
  - cbn [scalar_commit_fragment]. now apply ScalarWriteRangesTranslationFault.
Qed.
