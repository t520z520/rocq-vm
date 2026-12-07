(** * Source outcome classification for an aligned atomic operand *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace
  ScalarAccessSourceTranslationTotal ScalarAccessTranslatedAlignment
  ScalarAccessBoardExactPmaAtomicPolicy ScalarAccessBoardAlignedLoadTranslationTrapFull.

Open Scope Z_scope.

(** Total source translation supplies its own RAM trace. Once it succeeds,
    source physical protection either rejects the operand or permits an
    aligned access to the board's RAM. *)
Theorem scalar_exact_board_aligned_atomic_source_cases
    ram_size hid cs tlb priv acc is_lrsc va aw ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let eff := effective_priv cs priv acc in
  let w := atomic_width_to_access aw in
  0 < ram_size <= 0x80000000 ->
  ((acc = AccLoad /\ is_lrsc = true)
   \/ (acc = AccStore /\ is_lrsc = true)
   \/ (acc = AccAMO /\ is_lrsc = false)) ->
  is_aligned va w = true ->
  exists walk result,
    translate_addr_direct cfg cs tlb priv acc va walk result /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram /\
    Forall scalar_ram_load_store_success walk /\
    match result with
    | TransFault exc => exc = page_fault_exc acc \/ exc = access_fault_exc acc
    | TransOk pa _ =>
        is_aligned pa w = true /\
        ((pmp_check (csr_pmp cs) eff pa w acc = false \/
          pma_check_access cfg pa w acc is_lrsc false = None) \/
         (pmp_check (csr_pmp cs) eff pa w acc = true /\
          range_contains (vb_ram_base board) (vb_ram_size board) pa w = true /\
          pma_check_access cfg pa w acc is_lrsc false = Some pma_ram_attrs))
    end.
Proof.
  intros board cfg eff w Hsize Hkind Halign.
  destruct (scalar_sail_board_direct_translation_total ram_size hid cs tlb priv acc va ram
    Hsize) as (walk & result & Htranslation & Hbus & Htrace).
  exists walk, result.
  split; [exact Htranslation|]. split; [exact Hbus|]. split; [exact Htrace|].
  destruct result as [pa tlb'|exc]; cbn beta iota.
  - split.
    { exact (translate_addr_direct_success_preserves_alignment cfg cs tlb priv acc
        va walk pa tlb' w Htranslation Halign). }
    assert (Hpma : pma_check_access cfg pa w acc is_lrsc false =
      if range_contains (vb_ram_base board) (vb_ram_size board) pa w
      then Some pma_ram_attrs else None).
    { destruct (scalar_exact_board_atomic_pma_policy ram_size hid pa w Hsize)
        as (Hload & Hstore & Hamo).
      destruct Hkind as [(-> & ->)|[(-> & ->)|(-> & ->)]]; assumption. }
    destruct (pmp_check (csr_pmp cs) eff pa w acc) eqn:Hpmp.
    + destruct (range_contains (vb_ram_base board) (vb_ram_size board) pa w) eqn:Hrange.
      * right. exact (conj eq_refl (conj eq_refl Hpma)).
      * left. now right.
    + left. now left.
  - exact (scalar_direct_translation_fault_kind cfg cs tlb priv acc va walk exc Htranslation).
Qed.
