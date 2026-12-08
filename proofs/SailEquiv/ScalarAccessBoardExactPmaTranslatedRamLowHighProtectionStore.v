(** * A committed low RAM store before a translated high protection fault *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge RamChunks
  ScalarAccessWriteRangeSource ScalarAccessAlignedVirtualLoad.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_ram_low_high_protection_store
    cs priv tlb va w len second walk_low pa_low tlb_mid walk_high pa_high tlb'
    sys sys_walk sys_low sys_high (source : word64) :
  let eff := effective_priv cs priv AccStore in
  let bytes := word_to_le_bytes w source in
  let low_buffer := sbuf_enqueue_bytes_aux pa_low (firstn len bytes) in
  let trace := walk_low ++ scalar_drain_txns low_buffer ++ walk_high in
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) ->
  pma_check_range cfg pa_low (Z.of_nat len) AccStore false false = Some pma_ram_attrs ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len pma_ram_attrs) = None ->
  bus_txns_step bus walk_low sys sys_walk ->
  bus_txns_step bus (scalar_drain_txns low_buffer) sys_walk sys_low ->
  translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high (TransOk pa_high tlb') ->
  bus_txns_step bus walk_high sys_low sys_high ->
  forall fault,
    (pma_check_range cfg pa_high (Z.of_nat (snd second)) AccStore false false = None /\
      fault = fst second) \/
    (exists attrs fault_pa,
      pma_check_range cfg pa_high (Z.of_nat (snd second)) AccStore false false = Some attrs /\
      scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high (snd second) attrs) = Some fault_pa /\
      fault = scalar_fault_address (fst second) pa_high fault_pa) ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes trace
    (StoreFault ExcStoreAccessFault fault [] tlb') /\
  bus_txns_step bus trace sys sys_high.
Proof.
  intros eff bytes low_buffer trace Hactive Hplan Hlow Hpma Hallow Hwalk_low Hdrain
    Hhigh Hwalk_high fault Hfault.
  assert (Hmisaligned : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate. }
  assert (Hsource_high : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb_mid
    [second] (skipn len bytes) walk_high (StoreFault ExcStoreAccessFault fault [] tlb')).
  { destruct second as [address size]. cbn in Hhigh, Hfault |- *.
    destruct Hfault as [(Hpma_high & ->) | (attrs & fault_pa & Hpma_high & Hdeny & ->)].
    - eapply ScalarWriteRangesPmaFault; eassumption.
    - eapply ScalarWriteRangesPmpFault with (pa := pa_high) (attrs := attrs).
      + exact Hhigh.
      + exact Hpma_high.
      + exact Hdeny. }
  split.
  - unfold store_scalar_using. rewrite Hmisaligned.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) bytes trace
      (StoreFault ExcStoreAccessFault fault [] tlb')).
    rewrite Hactive, Hplan.
    exact (scalar_ram_write_range_prepend translate_addr_direct cfg cs priv tlb va pa_low len
      tlb_mid pma_ram_attrs bytes [second] walk_low walk_high
      (StoreFault ExcStoreAccessFault fault [] tlb') Hlow Hpma eq_refl Hallow Hsource_high).
  - unfold trace. eapply bus_txns_step_append; [exact Hwalk_low|].
    eapply bus_txns_step_append; [exact Hdrain|exact Hwalk_high].
Qed.
