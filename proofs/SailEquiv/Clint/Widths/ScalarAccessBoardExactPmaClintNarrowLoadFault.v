(** * Unsupported ordinary byte and halfword reads at CLINT register addresses *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessBoardClintWordLoadRoute
  ScalarAccessPmaRangeComposition.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_clint_narrow_load_fault_txn target w : BusTxn :=
  (BusLoad (scalar_clint_word_address target) w RData, BusFault).

Lemma scalar_exact_board_clint_narrow_load_fault_route target w sys :
  w = W1 \/ w = W2 ->
  bus_txns_step (bus_route_step board (MasterHart 0))
    [scalar_clint_narrow_load_fault_txn target w] sys sys.
Proof.
  intros [-> | ->]; destruct target as [|compare high]; try (destruct compare, high);
    destruct sys.
  all: econstructor; [eapply Route_CLINT; reflexivity | constructor].
Qed.

Theorem scalar_exact_board_clint_narrow_load_fault_body target w cs priv tlb sys s :
  let pa := scalar_clint_word_address target in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  w = W1 \/ w = W2 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  exists trace,
    sail_run handle (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr pa) (width_bytes_Z w))
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa w
      [scalar_clint_narrow_load_fault_txn target w] (LoadFault ExcLoadAccessFault pa tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_narrow_load_fault_txn target w] sys sys.
Proof.
  intros pa mem eff Hnarrow Hhart Hbare Hallow.
  assert (Hsource : load_scalar_using translate_addr_direct cfg cs priv [] tlb pa w
    [scalar_clint_narrow_load_fault_txn target w] (LoadFault ExcLoadAccessFault pa tlb)).
  { assert (Halign : is_aligned pa w = true).
    { unfold pa. destruct Hnarrow as [-> | ->]; destruct target as [|compare high];
        try (destruct compare, high); reflexivity. }
    assert (Hsplits : split_access_chunks pa w = [(pa, w)]).
    { unfold pa. destruct Hnarrow as [-> | ->]; destruct target as [|compare high];
        try (destruct compare, high); reflexivity. }
    assert (Hpma : pma_check_access cfg pa w AccLoad false false = Some pma_mmio_attrs).
    { unfold pa. destruct Hnarrow as [-> | ->]; destruct target as [|compare high];
        try (destruct compare, high); reflexivity. }
    unfold load_scalar_using. rewrite Halign, andb_false_r, Hsplits.
    apply LoadChunks_Fault.
    change (load_chunk_using translate_addr_direct cfg cs priv [] tlb pa w
      ([] ++ [(BusLoad pa w RData, BusFault)]) (LoadFault ExcLoadAccessFault pa tlb)).
    eapply LoadChunk_BusFault with (pa := pa) (attrs := pma_mmio_attrs).
    - now apply TransDirect_Bare.
    - exact Hallow.
    - exact Hpma.
    - now right. }
  assert (Hdevice : exists trace,
    sail_run (with_registers reject_effects)
      (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr pa) (width_bytes_Z w))
      s (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) s trace).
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
    eexists. unfold Sail.mmio_read.
    eapply sail_run_bind; [exact Hwithin|].
    cbn beta iota. unfold Sail.clint_load.
    do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
    unfold pa. destruct Hnarrow as [-> | ->]; destruct target as [|compare high];
      try (destruct compare, high); constructor. }
  destruct Hdevice as (trace & Hdevice).
  exists trace. split.
  - now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - split; [exact Hsource|now apply scalar_exact_board_clint_narrow_load_fault_route].
Qed.
