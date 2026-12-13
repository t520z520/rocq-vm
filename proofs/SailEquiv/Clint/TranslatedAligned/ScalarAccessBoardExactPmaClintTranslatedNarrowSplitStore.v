(** * Translated singleton store ranges rejected at the first narrow CLINT fragment *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaBareLoadDenial ScalarAccessBoardExactPmaClintNarrowWindowSource.

From RocqVMProofs.SailEquiv Require Import RamChunks MemComposition
  ScalarAccessBoardExactPmaClintSplitWindowSource
  ScalarAccessBoardExactPmaClintNarrowSplitStoreClassify ScalarAccessPagedFetchDirect.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Local Lemma scalar_translated_store_pte_alignment_eq lvl pte (va : vaddr) w :
  is_aligned (pte_compose_paddr lvl pte va) w = is_aligned va w.
Proof.
  pose proof (scalar_pte_compose_paddr_alignment lvl pte va w) as Hcompose.
  pose proof (bv_unsigned_in_range 64 va) as Hva.
  pose proof (bv_unsigned_in_range 64 (pte_compose_paddr lvl pte va)) as Hpa.
  assert (Hw : 0 < width_bytes_Z w) by (destruct w; reflexivity).
  unfold is_aligned.
  rewrite <- (Z.rem_mod_nonneg (bv_unsigned va) (width_bytes_Z w)) by lia.
  rewrite <- (Z.rem_mod_nonneg (bv_unsigned (pte_compose_paddr lvl pte va))
    (width_bytes_Z w)) by lia.
  now rewrite Hcompose.
Qed.

Lemma scalar_exact_board_translated_alignment_eq cs priv access tlb va walk pa tlb' w :
  translate_addr_direct cfg cs tlb priv access va walk (TransOk pa tlb') ->
  is_aligned pa w = is_aligned va w.
Proof.
  intro Htranslate. inversion Htranslate; subst; try reflexivity.
  all: apply scalar_translated_store_pte_alignment_eq.
Qed.

Lemma scalar_exact_board_translated_store_alignment_eq cs priv tlb va walk pa tlb' w :
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  is_aligned pa w = is_aligned va w.
Proof. exact (scalar_exact_board_translated_alignment_eq cs priv AccStore tlb va walk pa tlb' w). Qed.

Local Lemma scalar_clint_split_add_zero (pa : paddr) : bv_add_Z pa 0 = pa.
Proof.
  apply bv_eq. rewrite bv_add_Z_unsigned, Z.add_0_r.
  apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma translated_narrow_split_prefix pa w chunk source :
  scalar_clint_window_narrow_split pa w chunk ->
  firstn (width_bytes chunk) (word_to_le_bytes w source) = word_to_le_bytes chunk source.
Proof. intros ([-> | [-> | ->]] & [-> | ->] & _); reflexivity. Qed.

Local Lemma translated_narrow_split_checks_allow pa w chunk cs eff :
  scalar_clint_window_narrow_split pa w chunk ->
  (forall i, 0 <= i < Z.of_nat (scalar_clint_window_split_count w chunk) ->
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (i * width_bytes_Z chunk)) chunk AccStore = true) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa (width_bytes w) pma_mmio_attrs) = None.
Proof.
  intros Hscope Hallow. rewrite (scalar_clint_window_split_checks _ _ _ _ _ _ Hscope).
  match goal with
  | |- scalar_first_denied (map ?f ?indices) = None =>
      assert (Hall : Forall (fun i => (let '(_, _, allowed) := f i in allowed) = true) indices)
  end.
  { apply Forall_forall. intros i Hi.
    apply in_seq in Hi. cbn beta iota zeta. apply Hallow. lia. }
  induction Hall as [|i rest Hi _ IH]; cbn [map scalar_first_denied]; [reflexivity|].
  cbn beta iota zeta in Hi. now rewrite Hi.
Qed.

Theorem scalar_exact_board_clint_translated_narrow_split_store_rejected
    va pa w chunk (source : word64) cs priv tlb tlb' walk sys sys_walk :
  let eff := effective_priv cs priv AccStore in
  let txn := scalar_clint_window_store_fault_txn pa chunk source in
  scalar_clint_window_narrow_split pa w chunk ->
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys_walk ->
  (forall i, 0 <= i < Z.of_nat (scalar_clint_window_split_count w chunk) ->
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (i * width_bytes_Z chunk)) chunk AccStore = true) ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
    (walk ++ [txn]) (StoreFault ExcStoreAccessFault va [] tlb') /\
  bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ [txn]) sys sys_walk.
Proof.
  intros eff txn Hscope Hva Hplan Htranslation Hwalk Hallow.
  pose proof Hscope as (_ & Hchunk & Hrange & Halign & _).
  pose proof (scalar_clint_window_narrow_split_count pa w chunk Hscope) as Hcount.
  pose proof (Hallow 0 ltac:(lia)) as Hfirst.
  rewrite Z.mul_0_l, scalar_clint_split_add_zero in Hfirst.
  split.
  - unfold store_scalar_using. rewrite Hva.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w)
      (word_to_le_bytes w source) (walk ++ [txn]) (StoreFault ExcStoreAccessFault va [] tlb')).
    rewrite Hplan.
    assert (Hsource : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(va, width_bytes w)]
      (word_to_le_bytes w source) (walk ++ [txn])
      (StoreFault ExcStoreAccessFault (scalar_fault_address va pa pa) [] tlb')).
    { eapply ScalarWriteRangesBusFault with (pa := pa) (attrs := pma_mmio_attrs)
        (ts1 := walk) (ts2 := [txn]).
      - exact Htranslation.
      - apply scalar_clint_window_pma; [|exact Hrange|tauto].
        destruct w; cbv [width_bytes_Z width_bytes]; lia.
      - cbv zeta. fold eff.
        exact (translated_narrow_split_checks_allow pa w chunk cs eff Hscope Hallow).
      - cbv zeta. fold eff.
        rewrite (scalar_clint_window_split_checks _ _ _ _ _ _ Hscope).
        destruct (scalar_clint_window_split_count w chunk) as [|n]; [lia|].
        cbn [seq map]. rewrite Z.mul_0_l, scalar_clint_split_add_zero, Hfirst.
        exists (Some pa), [txn]. split; [|split; reflexivity].
        rewrite firstn_all2 by (rewrite length_word_to_le_bytes; lia).
        unfold txn, scalar_clint_window_store_fault_txn.
        rewrite <- (translated_narrow_split_prefix pa w chunk source Hscope).
        apply ScalarWriteIoFault. }
    unfold scalar_fault_address in Hsource. now rewrite Z.sub_diag, scalar_clint_split_add_zero in Hsource.
  - eapply bus_txns_step_append; [exact Hwalk|].
    apply scalar_clint_window_store_fault_route; [exact Hchunk|].
    now apply (scalar_clint_window_split_first_range pa w).
Qed.

Theorem scalar_exact_board_clint_translated_narrow_split_store_pmp_denied
    va pa w chunk denied (source : word64) cs priv tlb tlb' walk :
  let fault := bv_add_Z pa (Z.of_nat denied * width_bytes_Z chunk) in
  let eff := effective_priv cs priv AccStore in
  scalar_clint_window_narrow_split pa w chunk ->
  (denied < scalar_clint_window_split_count w chunk)%nat ->
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  (forall i, (i < denied)%nat ->
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (Z.of_nat i * width_bytes_Z chunk)) chunk AccStore = true) ->
  pmp_check (csr_pmp cs) eff fault chunk AccStore = false ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
    walk (StoreFault ExcStoreAccessFault (scalar_fault_address va pa fault) [] tlb').
Proof.
  intros fault eff Hscope Hidx Hva Hplan Htranslation Hbefore Hafter.
  pose proof Hscope as (_ & _ & Hrange & Halign & _).
  assert (Hscan : forall start count, (start <= denied < start + count)%nat ->
    scalar_first_denied
      (map (fun i =>
        let addr := bv_add_Z pa (Z.of_nat i * width_bytes_Z chunk) in
        (addr, chunk, pmp_check (csr_pmp cs) eff addr chunk AccStore)) (seq start count)) =
      Some fault).
  { intros start count. revert start.
    induction count as [|count IH]; intros start Hspan; [lia|].
    cbn [seq map scalar_first_denied].
    destruct (Nat.eq_dec start denied) as [-> | Hne].
    - fold fault. now rewrite Hafter.
    - rewrite Hbefore by lia. apply IH. lia. }
  unfold store_scalar_using. rewrite Hva.
  change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w)
    (word_to_le_bytes w source) walk
    (StoreFault ExcStoreAccessFault (scalar_fault_address va pa fault) [] tlb')).
  rewrite Hplan.
  eapply ScalarWriteRangesPmpFault with (pa := pa) (attrs := pma_mmio_attrs).
  - exact Htranslation.
  - apply scalar_clint_window_pma; [|exact Hrange|now right].
    destruct w; cbv [width_bytes]; lia.
  - cbv zeta. fold eff.
    rewrite (scalar_clint_window_split_checks _ _ _ _ _ _ Hscope).
    apply Hscan. lia.
Qed.

Theorem scalar_exact_board_clint_translated_narrow_split_store_fault va pa w chunk
    (source : word64) cs priv tlb tlb' walk sys sys_walk :
  let eff := effective_priv cs priv AccStore in
  scalar_clint_window_narrow_split pa w chunk ->
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys_walk ->
  exists fault suffix,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
      (walk ++ suffix) (StoreFault ExcStoreAccessFault fault [] tlb') /\
    bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ suffix) sys sys_walk.
Proof.
  intros eff Hscope Hva Hplan Htranslation Hwalk.
  destruct (scalar_clint_narrow_split_store_pmp_cases pa w chunk cs eff)
    as [Hallow | (denied & Hidx & Hdenied & Hbefore)].
  - exists va, [scalar_clint_window_store_fault_txn pa chunk source].
    exact (scalar_exact_board_clint_translated_narrow_split_store_rejected
      va pa w chunk source cs priv tlb tlb' walk sys sys_walk Hscope Hva Hplan Htranslation Hwalk Hallow).
  - exists (scalar_fault_address va pa (bv_add_Z pa (Z.of_nat denied * width_bytes_Z chunk))), [].
    rewrite app_nil_r. split; [|exact Hwalk].
    exact (scalar_exact_board_clint_translated_narrow_split_store_pmp_denied
      va pa w chunk denied source cs priv tlb tlb' walk Hscope Hidx Hva Hplan Htranslation Hbefore Hdenied).
Qed.
