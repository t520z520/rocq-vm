(** * A high SIG device fault follows from permitted physical checks and the native fragment width *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge RamChunks
  ScalarAccessWriteRangeSource ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardSigStoreRouteFocused.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreDeviceFault.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_ram_low_sig_high_store_device_fault_from_permission_checks
    cs priv tlb va w len second walk_low pa_low tlb_mid walk_high tlb'
    sys sys_walk sys_low sys_high (source : word64) :
  let eff := effective_priv cs priv AccStore in
  let bytes := word_to_le_bytes w source in
  let low_buffer := sbuf_enqueue_bytes_aux pa_low (firstn len bytes) in
  let pa := scalar_board_sig_version_write_pa_focused in
  let fault := fst second in
  let chunk := scalar_uniform_width pa (snd second) in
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
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa (snd second) pma_mmio_attrs) = None ->
  chunk <> W4 ->
  bus_txns_step bus walk_high sys_low sys_high ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes trace
    (StoreFault ExcStoreAccessFault fault [] tlb') /\
  bus_txns_step bus trace sys sys_high.
Proof.
  intros eff bytes low_buffer pa fault chunk payload txn trace Hactive Hplan Hlow Hpma_low Hallow_low
    Hroute_low Hdrain Hhigh Hpma_high Hallow_high Hchunk Hroute_high.
  assert (Hsize : (0 < snd second)%nat).
  { clear - Hplan.
    unfold scalar_virtual_ranges in Hplan. cbn [andb] in Hplan.
    set (room := 4096 - bv_unsigned va mod 4096) in *.
    destruct (room <? Z.of_nat (width_bytes w)) eqn:Hspill; [|discriminate].
    apply Z.ltb_lt in Hspill.
    pose proof (f_equal (fun ranges => snd (nth 1 ranges (va, 0%nat))) Hplan) as Hsecond.
    change ((width_bytes w - Z.to_nat room)%nat = snd second) in Hsecond.
    assert (Hroom : 0 <= room).
    { unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(reflexivity)). lia. }
    pose proof (Z2Nat.id room Hroom). lia. }
  destruct (scalar_physical_checks_permitted_head cs eff AccStore pa
    (snd second) pma_mmio_attrs Hsize Hallow_high) as (tail & Hhead & Htail).
  exact (scalar_exact_board_translated_ram_low_sig_high_store_device_fault
    cs priv tlb va w len second walk_low pa_low tlb_mid walk_high tlb' chunk tail
    sys sys_walk sys_low sys_high source Hactive Hplan Hlow Hpma_low Hallow_low
    Hroute_low Hdrain Hhigh Hpma_high Hhead Htail Hchunk Hroute_high).
Qed.
