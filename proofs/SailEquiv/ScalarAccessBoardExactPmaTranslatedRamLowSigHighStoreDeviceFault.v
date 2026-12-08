(** * A rejected narrow SIG write after a committed low RAM store *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge RamChunks
  ScalarAccessWriteRangeSource ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardSigStoreRouteFocused.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Lemma scalar_exact_board_sig_version_rejected_store_route w value sys :
  w <> W4 ->
  bus_txns_step bus [(BusStore scalar_board_sig_version_write_pa_focused w value, BusFault)]
    sys sys.
Proof.
  intros Hw. econstructor; [|constructor].
  destruct sys as [harts rom ram clint plic uart blk sig].
  eapply (@Route_SailSig board (MasterHart 0)
    (BusStore scalar_board_sig_version_write_pa_focused w value)
    (BuildSysState harts rom ram clint plic uart blk sig) BusFault sig).
  - destruct w; vm_compute; reflexivity.
  - destruct w; [reflexivity | reflexivity | contradiction | reflexivity].
Qed.

Lemma scalar_physical_checks_permitted_head cs eff access pa size attrs :
  (0 < size)%nat ->
  scalar_first_denied (scalar_physical_checks cs eff access pa size attrs) = None ->
  exists tail,
    scalar_physical_checks cs eff access pa size attrs =
      (pa, scalar_uniform_width pa size, true) :: tail /\
    scalar_first_denied tail = None.
Proof.
  intros Hsize Hallow.
  pose proof (scalar_uniform_width_covers pa size) as Hcovers.
  cbv zeta in Hcovers.
  unfold scalar_physical_checks in Hallow |- *.
  set (chunk := scalar_uniform_width pa size) in *.
  destruct (size / width_bytes chunk)%nat as [|count] eqn:Hcount.
  { cbn in Hcovers. lia. }
  cbn beta iota zeta in Hallow |- *.
  cbn [seq map Nat.mul Z.of_nat] in Hallow |- *.
  rewrite bv_add_Z_0 in Hallow |- *.
  destruct (if scalar_aligned_odd_range pa size
    then match pma_mem_type attrs with
      | MainMemory => true
      | IOMemory => negb (pma_writable attrs)
      end &&
      pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa) (Z.of_nat size) access all_pmp_indices
    else pmp_check (csr_pmp cs) eff pa chunk access) eqn:Hhead.
  - eexists. split; [reflexivity|exact Hallow].
  - discriminate.
Qed.

Theorem scalar_exact_board_translated_ram_low_sig_high_store_device_fault
    cs priv tlb va w len second walk_low pa_low tlb_mid walk_high tlb' chunk tail
    sys sys_walk sys_low sys_high (source : word64) :
  let eff := effective_priv cs priv AccStore in
  let bytes := word_to_le_bytes w source in
  let low_buffer := sbuf_enqueue_bytes_aux pa_low (firstn len bytes) in
  let pa := scalar_board_sig_version_write_pa_focused in
  let fault := fst second in
  let payload := le_bytes_to_word64 (firstn (width_bytes chunk)
    (firstn (snd second) (skipn len bytes))) in
  let txn := (BusStore pa chunk payload, BusFault) in
  let trace := walk_low ++ scalar_drain_txns low_buffer ++ walk_high ++ [txn] in
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) ->
  pma_check_range cfg pa_low (Z.of_nat len) AccStore false false = Some pma_ram_attrs ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len pma_ram_attrs) = None ->
  bus_txns_step bus walk_low sys sys_walk ->
  bus_txns_step bus (scalar_drain_txns low_buffer) sys_walk sys_low ->
  translate_addr_direct cfg cs tlb_mid priv AccStore fault walk_high (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat (snd second)) AccStore false false = Some pma_mmio_attrs ->
  scalar_physical_checks cs eff AccStore pa (snd second) pma_mmio_attrs = (pa, chunk, true) :: tail ->
  scalar_first_denied tail = None ->
  chunk <> W4 ->
  bus_txns_step bus walk_high sys_low sys_high ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes trace
    (StoreFault ExcStoreAccessFault fault [] tlb') /\
  bus_txns_step bus trace sys sys_high.
Proof.
  intros eff bytes low_buffer pa fault payload txn trace Hactive Hplan Hlow Hpma_low Hallow_low
    Hroute_low Hdrain Hhigh Hpma_high Hchecks Htail Hchunk Hroute_high.
  assert (Hmisaligned : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate. }
  assert (Hsource_high : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb_mid
    [second] (skipn len bytes) (walk_high ++ [txn]) (StoreFault ExcStoreAccessFault fault [] tlb')).
  { assert (Haddress : scalar_fault_address fault pa pa = fault).
    { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
    rewrite <- Haddress.
    replace second with (fault, snd second) at 1.
    - eapply ScalarWriteRangesBusFault with (pa := pa) (attrs := pma_mmio_attrs).
      + exact Hhigh.
      + exact Hpma_high.
      + cbv beta iota zeta. fold eff. rewrite Hchecks. exact Htail.
      + cbv beta iota zeta. fold eff. rewrite Hchecks.
        exists (Some pa), [txn]. split; [apply ScalarWriteIoFault | split; reflexivity].
    - unfold fault. now destruct second. }
  split.
  - unfold store_scalar_using. rewrite Hmisaligned.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) bytes trace
      (StoreFault ExcStoreAccessFault fault [] tlb')).
    rewrite Hactive, Hplan.
    exact (scalar_ram_write_range_prepend translate_addr_direct cfg cs priv tlb va pa_low len
      tlb_mid pma_ram_attrs bytes [second] walk_low (walk_high ++ [txn])
      (StoreFault ExcStoreAccessFault fault [] tlb') Hlow Hpma_low eq_refl Hallow_low Hsource_high).
  - unfold trace. eapply bus_txns_step_append; [exact Hroute_low|].
    eapply bus_txns_step_append; [exact Hdrain|].
    eapply bus_txns_step_append; [exact Hroute_high|].
    exact (scalar_exact_board_sig_version_rejected_store_route chunk payload sys_high Hchunk).
Qed.
