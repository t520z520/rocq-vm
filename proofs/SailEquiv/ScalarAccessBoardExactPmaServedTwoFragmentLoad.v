(** * Recover a successful cross-page LOAD policy from its served source trace *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailScalarPhysicalBus
  ScalarAccessGeometry ScalarAccessAlignedVirtualLoad ScalarAccessMisalignedRam
  ScalarAccessServedSingleReadRange ScalarAccessServedReadChunkRange
  ScalarAccessServedTwoReadRanges ScalarAccessBoardExactPmaRamRange
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Local Lemma scalar_exact_board_served_read_fragment sys h s tlb va len txns bytes final_tlb :
  let ram := sys_ram sys in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  (1 <= len <= 8)%nat ->
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)] txns
    (LoadOk bytes final_tlb) ->
  bus_txns_step bus txns ram ram ->
  exists pa walk,
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa final_tlb) /\
    bus_txns_step bus walk ram ram /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true.
Proof.
  intros ram cs priv eff Hboundary Hlen Hsource Hbus.
  destruct (scalar_served_singleton_read_route (vb_ram_base board) (vb_ram_size board)
    cfg cs priv tlb va len txns bytes final_tlb ram Hsource Hbus)
    as (pa & attrs & walk & reads & _ & Htranslate & Hpma & Hallowed & Hchunks & Hwalk & Hreads).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true).
  { eapply scalar_served_physical_read_in_board_ram; eassumption. }
  pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hcontrols.
  pose proof (scalar_exact_board_sv39_pma _ _ Hcontrols) as Htable.
  destruct (scalar_exact_board_ram_range_permissions 0x80000000 s pa len false
    Hsize Hlen Hrange Htable) as (Hram_pma & _).
  change (pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some pma_ram_attrs) in Hram_pma.
  rewrite Hram_pma in Hpma. inversion Hpma. subst attrs.
  exists pa, walk. exact (conj Htranslate (conj Hwalk (conj Hallowed Hrange))).
Qed.

Lemma scalar_paged_cross_page_load_plan paged va w :
  let room := 4096 - bv_unsigned va mod 4096 in
  let width := width_bytes_Z w in
  let va_high := @add_vec_int 64 va room in
  let len_low := Z.to_nat room in
  let len_high := Z.to_nat (width - room) in
  paged = true ->
  room < width ->
  is_aligned va w = false /\
  scalar_virtual_ranges paged va w = [(va, len_low); (va_high, len_high)] /\
  (1 <= len_low <= 8)%nat /\ (1 <= len_high <= 8)%nat.
Proof.
  intros room width va_high len_low len_high Hpaged Hcross.
  assert (Hwidth : 1 <= width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hroom : 0 < room).
  { unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
  change (room < width) in Hcross.
  assert (Hcross_test : (room <? width) = true) by now apply Z.ltb_lt.
  assert (Hranges : scalar_virtual_ranges paged va w = [(va, len_low); (va_high, len_high)]).
  { change ((if (paged && (room <? width))%bool
      then [(va, len_low); (bv_add_Z va room, (width_bytes w - len_low)%nat)]
      else [(va, width_bytes w)]) = [(va, len_low); (va_high, len_high)]).
    rewrite Hpaged, Hcross_test. unfold va_high, len_low, len_high.
    rewrite sail_scalar_address_offset, Z2Nat.inj_sub by lia.
    unfold width, width_bytes_Z. now rewrite Nat2Z.id. }
  assert (Hmisalign : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w paged Halign) in Hranges.
    discriminate Hranges. }
  assert (Hlow_len : (1 <= len_low <= 8)%nat).
  { unfold len_low. split; apply Nat2Z.inj_le; rewrite Z2Nat.id by lia; lia. }
  assert (Hhigh_len : (1 <= len_high <= 8)%nat).
  { unfold len_high. split; apply Nat2Z.inj_le; rewrite Z2Nat.id by lia; lia. }
  exact (conj Hmisalign (conj Hranges (conj Hlow_len Hhigh_len))).
Qed.

Theorem scalar_exact_board_served_two_fragment_load_policy sys h s tlb va w txns bytes final_tlb :
  let ram := sys_ram sys in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let room := 4096 - bv_unsigned va mod 4096 in
  let width := width_bytes_Z w in
  let va_high := @add_vec_int 64 va room in
  let len_low := Z.to_nat room in
  let len_high := Z.to_nat (width - room) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  translation_active cs eff = true ->
  room < width ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w txns (LoadOk bytes final_tlb) ->
  bus_txns_step bus txns ram ram ->
  exists pa_low mid_tlb walk_low pa_high walk_high,
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
    translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransOk pa_high final_tlb) /\
    bus_txns_step bus walk_low ram ram /\
    bus_txns_step bus walk_high ram ram /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_low len_low pma_ram_attrs) = None /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_high len_high pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len_low = true /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high len_high = true.
Proof.
  intros ram cs priv eff room width va_high len_low len_high Hboundary Hpaged Hcross Hsource Hbus.
  destruct (scalar_paged_cross_page_load_plan (translation_active cs eff) va w Hpaged Hcross)
    as (Hmisalign & Hranges & Hlow_len & Hhigh_len).
  pose proof (proj1 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
    tlb va w txns (LoadOk bytes final_tlb) eq_refl Hmisalign) Hsource) as Hread.
  change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w) txns (LoadOk bytes final_tlb)) in Hread.
  rewrite Hranges in Hread.
  destruct (scalar_served_two_read_ranges (vb_ram_base board) (vb_ram_size board) cfg cs priv
    tlb va len_low va_high len_high txns bytes final_tlb ram Hread Hbus)
    as (mid_tlb & prefix & suffix & low & high & _ & _ & Hlow & Hhigh & Hprefix & Hsuffix).
  destruct (scalar_exact_board_served_read_fragment sys h s tlb va len_low prefix low mid_tlb
    Hboundary Hlow_len Hlow Hprefix) as (pa_low & walk_low & Htrans_low & Hwalk_low & Hallow_low & Hrange_low).
  destruct (scalar_exact_board_served_read_fragment sys h s mid_tlb va_high len_high suffix high final_tlb
    Hboundary Hhigh_len Hhigh Hsuffix) as (pa_high & walk_high & Htrans_high & Hwalk_high & Hallow_high & Hrange_high).
  exists pa_low, mid_tlb, walk_low, pa_high, walk_high.
  exact (conj Htrans_low (conj Htrans_high (conj Hwalk_low (conj Hwalk_high
    (conj Hallow_low (conj Hallow_high (conj Hrange_low Hrange_high))))))).
Qed.
