(** * Aligned nonstandard first fragments in the CLINT aperture *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).


Lemma scalar_clint_aligned_nonstandard_first_denied cs eff pa len acc :
  (0 < len)%nat ->
  scalar_aligned_odd_range pa len = true ->
  scalar_first_denied (scalar_physical_checks cs eff acc pa len pma_mmio_attrs) = Some pa.
Proof.
  intros Hlen Hodd.
  pose proof (scalar_uniform_width_covers pa len) as Hcover.
  unfold scalar_physical_checks. rewrite Hodd.
  set (chunk := scalar_uniform_width pa len) in *.
  change ((len / width_bytes chunk) * width_bytes chunk = len)%nat in Hcover.
  destruct (len / width_bytes chunk)%nat as [|more] eqn:Hcount.
  - cbn [Nat.mul] in Hcover. lia.
  - cbn [seq map scalar_first_denied Nat.mul Z.of_nat].
    change (Some (bv_add_Z pa 0) = Some pa).
    now rewrite bv_add_Z_0.
Qed.

Theorem scalar_exact_board_clint_translated_first_store_range_nonstandard
    va pa w len rest (source : word64) cs priv tlb tlb' walk sys sys_walk :
  let eff := effective_priv cs priv AccStore in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = (va, len) :: rest ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys_walk ->
  (0 < len)%nat ->
  scalar_clint_window pa (Z.of_nat len) ->
  scalar_aligned_odd_range pa len = true ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
    walk (StoreFault ExcStoreAccessFault va [] tlb') /\
  bus_txns_step bus walk sys sys_walk.
Proof.
  intros eff Hva Hactive Hplan Htranslation Hwalk Hlen Hrange Hodd.
  split; [|exact Hwalk].
  unfold store_scalar_using. rewrite Hva.
  change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w)
    (word_to_le_bytes w source) walk (StoreFault ExcStoreAccessFault va [] tlb')).
  rewrite Hactive, Hplan.
  assert (Htarget : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
  replace (StoreFault ExcStoreAccessFault va [] tlb') with
    (StoreFault ExcStoreAccessFault (scalar_fault_address va pa pa) [] tlb')
    by now rewrite Htarget.
  eapply ScalarWriteRangesPmpFault with (pa := pa) (attrs := pma_mmio_attrs).
  - exact Htranslation.
  - apply scalar_clint_window_pma; [lia | exact Hrange | now right].
  - now apply scalar_clint_aligned_nonstandard_first_denied.
Qed.
