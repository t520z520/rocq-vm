(** * Paged stores that fault within their first virtual range on CLINT *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge RamChunks
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_first_store_range_pmp_denied
    va pa w len rest denied (source : word64) cs priv tlb tlb' walk sys sys_walk :
  let eff := effective_priv cs priv AccStore in
  let chunk := scalar_uniform_width pa len in
  let offset i := bv_add_Z pa (Z.of_nat (i * width_bytes chunk)%nat) in
  let fault := offset denied in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = (va, len) :: rest ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys_walk ->
  (0 < len)%nat ->
  scalar_clint_window pa (Z.of_nat len) ->
  scalar_aligned_odd_range pa len = false ->
  (denied < len / width_bytes chunk)%nat ->
  (forall i, (i < denied)%nat ->
    pmp_check (csr_pmp cs) eff (offset i) chunk AccStore = true) ->
  pmp_check (csr_pmp cs) eff fault chunk AccStore = false ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
    walk (StoreFault ExcStoreAccessFault (scalar_fault_address va pa fault) [] tlb') /\
  bus_txns_step bus walk sys sys_walk.
Proof.
  intros eff chunk offset fault Hva Hactive Hplan Htranslation Hwalk Hlen Hrange Hodd Hindex
    Hbefore Hafter.
  assert (Hscan : forall start count, (start <= denied < start + count)%nat ->
    scalar_first_denied
      (map (fun i => (offset i, chunk, pmp_check (csr_pmp cs) eff (offset i) chunk AccStore))
        (seq start count)) = Some fault).
  { intros start count. revert start.
    induction count as [|count IH]; intros start Hspan; [lia|].
    cbn [seq map scalar_first_denied].
    destruct (Nat.eq_dec start denied) as [-> | Hne].
    - fold fault. now rewrite Hafter.
    - rewrite Hbefore by lia. apply IH. lia. }
  split; [|exact Hwalk].
  unfold store_scalar_using. rewrite Hva.
  change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w)
    (word_to_le_bytes w source) walk
    (StoreFault ExcStoreAccessFault (scalar_fault_address va pa fault) [] tlb')).
  rewrite Hactive, Hplan.
  eapply ScalarWriteRangesPmpFault with (pa := pa) (attrs := pma_mmio_attrs).
  - exact Htranslation.
  - apply scalar_clint_window_pma; [lia | exact Hrange | now right].
  - cbv zeta. fold eff. unfold scalar_physical_checks. rewrite Hodd. cbn beta iota zeta.
    fold chunk offset. apply Hscan. lia.
Qed.

Theorem scalar_exact_board_clint_translated_first_store_range_device_rejected
    va pa w len rest (source : word64) cs priv tlb tlb' walk sys sys_walk :
  let eff := effective_priv cs priv AccStore in
  let chunk := scalar_uniform_width pa len in
  let offset i := bv_add_Z pa (Z.of_nat (i * width_bytes chunk)%nat) in
  let payload := le_bytes_to_word64 (firstn (width_bytes chunk) (firstn len (word_to_le_bytes w source))) in
  let txn := (BusStore pa chunk payload, BusFault) in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = (va, len) :: rest ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys_walk ->
  scalar_clint_window pa (Z.of_nat len) ->
  (width_bytes chunk <= len)%nat ->
  scalar_aligned_odd_range pa len = false ->
  scalar_clint_native_register_rejected pa chunk ->
  (forall i, (i < len / width_bytes chunk)%nat ->
    pmp_check (csr_pmp cs) eff (offset i) chunk AccStore = true) ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
    (walk ++ [txn]) (StoreFault ExcStoreAccessFault va [] tlb') /\
  bus_txns_step bus (walk ++ [txn]) sys sys_walk.
Proof.
  intros eff chunk offset payload txn Hva Hactive Hplan Htranslation Hwalk Hrange Hlen Hodd
    Hreject Hallow.
  assert (Hsize : (0 < width_bytes chunk)%nat) by (destruct chunk; cbv [width_bytes]; lia).
  assert (Hcount : (0 < len / width_bytes chunk)%nat).
  { apply Nat.div_str_pos. exact (conj Hsize Hlen). }
  assert (Hzero : offset 0%nat = pa).
  { unfold offset. cbn [Nat.mul Z.of_nat]. apply bv_add_Z_0. }
  assert (Hchunks : scalar_physical_checks cs eff AccStore pa len pma_mmio_attrs =
    map (fun i => (offset i, chunk, pmp_check (csr_pmp cs) eff (offset i) chunk AccStore))
      (seq 0 (len / width_bytes chunk))).
  { unfold scalar_physical_checks. now rewrite Hodd. }
  assert (Hall : scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_mmio_attrs) = None).
  { rewrite Hchunks.
    assert (Hall : Forall (fun i => pmp_check (csr_pmp cs) eff (offset i) chunk AccStore = true)
      (seq 0 (len / width_bytes chunk))).
    { apply Forall_forall. intros i Hi. apply in_seq in Hi. apply Hallow. lia. }
    assert (Hscan : forall indices,
      Forall (fun i => pmp_check (csr_pmp cs) eff (offset i) chunk AccStore = true) indices ->
      scalar_first_denied
        (map (fun i => (offset i, chunk, pmp_check (csr_pmp cs) eff (offset i) chunk AccStore))
          indices) = None).
    { intros indices Hpermissions.
      induction Hpermissions as [|i later Hi _ IH]; cbn [map scalar_first_denied].
      - reflexivity.
      - rewrite Hi. exact IH. }
    exact (Hscan _ Hall). }
  split.
  - unfold store_scalar_using. rewrite Hva.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w)
      (word_to_le_bytes w source) (walk ++ [txn]) (StoreFault ExcStoreAccessFault va [] tlb')).
    rewrite Hactive, Hplan.
    assert (Hsource : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      ((va, len) :: rest) (word_to_le_bytes w source) (walk ++ [txn])
      (StoreFault ExcStoreAccessFault (scalar_fault_address va pa pa) [] tlb')).
    { eapply ScalarWriteRangesBusFault with (pa := pa) (attrs := pma_mmio_attrs)
        (ts1 := walk) (ts2 := [txn]).
      - exact Htranslation.
      - apply scalar_clint_window_pma; [lia | exact Hrange | now right].
      - exact Hall.
      - cbv beta zeta. fold eff. rewrite Hchunks.
        pose proof (Hallow 0%nat Hcount) as Hfirst.
        destruct (len / width_bytes chunk)%nat as [|n]; [lia|].
        cbn [seq map]. rewrite Hfirst, Hzero.
        exists (Some pa), [txn]. split; [apply ScalarWriteIoFault|split; reflexivity]. }
    unfold scalar_fault_address in Hsource. now rewrite Z.sub_diag, bv_add_Z_0 in Hsource.
  - eapply bus_txns_step_append; [exact Hwalk|].
    assert (Hchunk : scalar_clint_window pa (width_bytes_Z chunk)).
    { unfold scalar_clint_window, width_bytes_Z in *. lia. }
    unfold txn, bus. destruct sys_walk as [harts rom ram clint plic uart blk sig].
    econstructor; [eapply Route_CLINT|constructor].
    + change (range_contains 0x02000000 0xC0000 pa chunk = true).
      apply bool_decide_true. exact Hchunk.
    + change (sail_clint_transaction 0x02000000 0xC0000
        (BusStore pa chunk payload) clint = (BusFault, clint)).
      unfold sail_clint_transaction, scalar_clint_native_register_rejected in *.
      now rewrite Hreject.
Qed.
