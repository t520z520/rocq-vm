(** * Unsupported ordinary byte and halfword writes at CLINT register addresses *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessBoardClintWordLoadRoute
  ScalarAccessPmaRangeComposition ScalarAccessExecuteStore.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_clint_narrow_store_fault_txn target w (source : word64) : BusTxn :=
  (BusStore (scalar_clint_word_address target) w
    (le_bytes_to_word64 (word_to_le_bytes w source)), BusFault).

Lemma scalar_exact_board_clint_narrow_store_fault_route target w (source : word64) sys :
  w = W1 \/ w = W2 ->
  bus_txns_step (bus_route_step board (MasterHart 0))
    [scalar_clint_narrow_store_fault_txn target w source] sys sys.
Proof.
  intros [-> | ->]; destruct target as [|compare high]; try (destruct compare, high);
    destruct sys.
  all: econstructor; [eapply Route_CLINT; reflexivity | constructor].
Qed.

Theorem scalar_exact_board_clint_narrow_store_fault_body target w (source : word64) cs priv tlb sys s :
  let pa := scalar_clint_word_address target in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  w = W1 \/ w = W2 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  exists trace,
    sail_run handle (Sail.mmio_write (ST.Physaddr pa) (width_bytes_Z w) (scalar_store_payload w source))
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w source)
      [scalar_clint_narrow_store_fault_txn target w source] (StoreFault ExcStoreAccessFault pa [] tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_narrow_store_fault_txn target w source] sys sys.
Proof.
  intros pa mem eff Hnarrow Hhart Hbare Hallow.
  assert (Hsource : store_scalar_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w source)
    [scalar_clint_narrow_store_fault_txn target w source] (StoreFault ExcStoreAccessFault pa [] tlb)).
  { assert (Halign : is_aligned pa w = true).
    { unfold pa. destruct Hnarrow as [-> | ->]; destruct target as [|compare high];
        try (destruct compare, high); reflexivity. }
    assert (Hsplits : split_access_chunks pa w = [(pa, w)]).
    { unfold pa. destruct Hnarrow as [-> | ->]; destruct target as [|compare high];
        try (destruct compare, high); reflexivity. }
    assert (Hpma : pma_check_access cfg pa w AccStore false false = Some pma_mmio_attrs).
    { unfold pa. destruct Hnarrow as [-> | ->]; destruct target as [|compare high];
        try (destruct compare, high); reflexivity. }
    unfold store_scalar_using. rewrite Halign, andb_false_r, Hsplits.
    apply StoreChunks_Fault. cbn zeta.
    rewrite firstn_all2 by (rewrite length_word_to_le_bytes; apply Nat.le_refl).
    change (store_chunk_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w source)
      ([] ++ [(BusStore pa w (le_bytes_to_word64 (word_to_le_bytes w source)), BusFault)]) (StoreFault ExcStoreAccessFault pa [] tlb)).
    eapply StoreChunk_IoBusFault with (pa := pa) (attrs := pma_mmio_attrs).
    - now apply TransDirect_Bare.
    - exact Hallow.
    - exact Hpma.
    - reflexivity.
    - reflexivity. }
  assert (Hdevice : exists trace,
    sail_run (with_registers reject_effects)
      (Sail.mmio_write (ST.Physaddr pa) (width_bytes_Z w) (scalar_store_payload w source))
      s (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) s trace).
  { assert (Hwithin : exists trace,
      sail_run (with_registers reject_effects)
        (Sail.within_clint (ST.Physaddr pa) (width_bytes_Z w)) s true s trace).
    { unfold Sail.within_clint.
      change (negb Sail.plat_have_clint) with false.
      eexists. eapply SailRunNext; [reflexivity|].
      cbn beta zeta. rewrite Hhart.
      unfold pa. destruct Hnarrow as [-> | ->]; destruct target as [|compare high];
        try (destruct compare, high); constructor. }
    destruct Hwithin as (twithin & Hwithin).
    eexists. unfold Sail.mmio_write.
    eapply sail_run_bind; [exact Hwithin|].
    cbn beta iota. unfold Sail.clint_store.
    do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
    unfold pa. destruct Hnarrow as [-> | ->]; destruct target as [|compare high];
      try (destruct compare, high); constructor. }
  destruct Hdevice as (trace & Hdevice).
  exists trace. split.
  - now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - split; [exact Hsource|now apply scalar_exact_board_clint_narrow_store_fault_route].
Qed.
