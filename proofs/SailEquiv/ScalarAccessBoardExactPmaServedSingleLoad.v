(** * Recover a single-fragment exact board LOAD policy from its served source result *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessMisalignedRam ScalarAccessServedSingleReadRange ScalarAccessServedReadChunkRange
  ScalarAccessBoardExactPmaRamRange ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslationReflect.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_served_single_load_policy sys h s tlb va w data_bus bytes final_tlb :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let ram := sys_ram sys in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let len := width_bytes w in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)] ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_bus
    (LoadOk bytes final_tlb) ->
  bus_txns_step bus data_bus ram ram ->
  exists pa walk reads,
    data_bus = walk ++ reads /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa final_tlb) /\
    bus_txns_step bus walk ram ram /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = None /\
    range_contains (vb_ram_base board) (vb_ram_size board) pa w = true.
Proof.
  intros board cfg ram bus cs priv eff len Hboundary Hmisalign Hranges Hload Hserved.
  pose proof (proj1 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
    tlb va w data_bus (LoadOk bytes final_tlb) eq_refl Hmisalign) Hload) as Hread.
  change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w) data_bus (LoadOk bytes final_tlb)) in Hread.
  rewrite Hranges in Hread.
  destruct (scalar_served_singleton_read_route (vb_ram_base board) (vb_ram_size board)
    cfg cs priv tlb va len data_bus bytes final_tlb ram Hread Hserved)
    as (pa & attrs & walk & reads & Htxns & Htranslate & Hpma & Hallowed & Hchunks & Hwalk & Hreads).
  assert (Hlen : (1 <= len <= 8)%nat) by (destruct w; cbv [len width_bytes]; lia).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true).
  { eapply scalar_served_physical_read_in_board_ram; eassumption. }
  pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hcontrols.
  pose proof (scalar_exact_board_sv39_pma _ _ Hcontrols) as Htable.
  destruct (scalar_exact_board_ram_range_permissions 0x80000000 s pa len false
    Hsize Hlen Hrange Htable) as (Hram_pma & _).
  change (pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some pma_ram_attrs) in Hram_pma.
  rewrite Hram_pma in Hpma. inversion Hpma. subst attrs.
  exists pa, walk, reads.
  exact (conj Htxns (conj Htranslate (conj Hwalk (conj Hallowed Hrange)))).
Qed.
