(** * A hole in the board's routable aperture that generated PMA permits *)
From Stdlib Require Import List String ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun MemComposition
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessBootPma ScalarAccessDataPmaAccess ScalarAccessPmaRangeComposition
  ScalarAccessReadRam ScalarAccessAlignedSource.

Import ListNotations.
Open Scope Z_scope.
Local Open Scope string_scope.

Definition scalar_sail_unrouted_mmio_pa : paddr := Z_to_bv 64 0x10000000.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition addr := scalar_sail_unrouted_mmio_pa.

Lemma scalar_sail_unrouted_mmio_source_pma_denies :
  pma_check_access (board_to_platform_cfg board 0) addr W4 AccLoad false false = None.
Proof. vm_compute. reflexivity. Qed.

Lemma scalar_sail_unrouted_mmio_source_load_fault cs priv tlb :
  translation_active cs (effective_priv cs priv AccLoad) = false ->
  load_scalar_using translate_addr_direct (board_to_platform_cfg board 0) cs priv [] tlb
    addr W4 [] (LoadFault ExcLoadAccessFault addr tlb).
Proof.
  intro Hbare.
  assert (Halign : is_aligned addr W4 = true) by reflexivity.
  unfold load_scalar_using. rewrite Halign, andb_false_r, split_access_chunks_aligned.
  - apply LoadChunks_Fault. eapply LoadChunk_PmpPmaFault.
    + exact (TransDirect_Bare _ _ _ _ _ _ Hbare).
    + right. exact scalar_sail_unrouted_mmio_source_pma_denies.
  - now apply ScalarAccessAlignedSource.scalar_aligned_remainder.
Qed.

Lemma scalar_sail_unrouted_mmio_generated_pma_allows s :
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  scalar_data_pma_allows s false addr 4.
Proof.
  intro Htable.
  eapply scalar_data_pma_allows_from_related_regions
    with (cfg := sail_rva20s64_platform) (attrs := pma_mmio_attrs).
  - rewrite Htable. exact (proj1 scalar_configured_pma_regions_agree).
  - lia.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Lemma scalar_sail_unrouted_mmio_is_not_a_device s rom ram :
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.within_mmio_readable (ST.Physaddr addr) 4)
    (s, mkSailPhysicalMemory rom ram) false (s, mkSailPhysicalMemory rom ram) trace.
Proof.
  intro Hhtif.
  destruct (sail_within_mmio_readable_non_mmio_width (vb_ram_base board) (vb_ram_size board)
    s ram addr 4 ltac:(lia) Hhtif ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity))
    as [trace Hrun].
  exists trace.
  exact (ram_read_run_embeds_into_scalar_board board rom _ _ _ _ _ _ Hrun).
Qed.

Lemma scalar_sail_unrouted_mmio_bus_replies_abort s mem :
  sail_scalar_physical_effects board _ (SI.MemRead (scalar_ram_read_request addr 4)) (s, mem) =
    Some (inr tt, (s, mem)).
Proof. vm_compute. reflexivity. Qed.

Lemma scalar_sail_unrouted_mmio_read_ram_exits s mem :
  run_sail 2 (sail_scalar_physical_effects board)
    (Sail.read_ram ST.Read_plain (ST.Load ST.Data) (ST.Physaddr addr) 4 false) (s, mem) =
    inr (SailFailure "exit").
Proof. vm_compute. reflexivity. Qed.

Local Lemma scalar_load_aperture_run_has_fuel {S A}
    (handle : effect_handler_on S) (m : ST.M A) s value final trace :
  sail_run handle m s value final trace ->
  exists fuel, run_sail fuel handle m s = inl (value, final, trace).
Proof.
  induction 1 as [value s | T oc k s response next value final trace Hstep Htail IH].
  - exists 1%nat. reflexivity.
  - destruct IH as [fuel Heval]. exists (Datatypes.S fuel).
    cbn [run_sail]. now rewrite Hstep, Heval.
Qed.

Lemma scalar_sail_unrouted_mmio_read_ram_has_no_return s mem value final trace :
  ~ sail_run (sail_scalar_physical_effects board)
    (Sail.read_ram ST.Read_plain (ST.Load ST.Data) (ST.Physaddr addr) 4 false)
    (s, mem) value final trace.
Proof.
  intro Hrun. destruct (scalar_load_aperture_run_has_fuel _ _ _ _ _ _ Hrun) as [fuel Heval].
  destruct fuel as [|[|fuel]]; vm_compute in Heval; discriminate.
Qed.
