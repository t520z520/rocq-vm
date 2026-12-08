(** * Routing a first CLINT fragment of a two-page scalar load *)
From Stdlib Require Import List ZArith Lia Arith.PeanoNat.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import RamChunks
  ScalarAccessBoardExactPmaAddresses ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintApertureEdges ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedMisalignedLoadFirstSource
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstWord
  ScalarAccessBoardExactPmaClintAlignedLoadRegister ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaClintAlignedLoadDeviceSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Lemma scalar_clint_translated_first_load_nonstandard_fault va pa w len rest cs priv tlb tlb' walk sys sys' :
  let eff := effective_priv cs priv AccLoad in
  let chunk := scalar_uniform_width pa len in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = (va, len) :: rest ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  scalar_clint_window pa (Z.of_nat len) ->
  (width_bytes chunk <= len)%nat ->
  scalar_aligned_odd_range pa len = true ->
  bus_txns_step bus walk sys sys' ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk
    (LoadFault ExcLoadAccessFault va tlb') /\
  bus_txns_step bus walk sys sys'.
Proof.
  intros eff chunk Hva Hactive Hplan Htranslate Hwindow Hlen Hodd Hwalk.
  split; [|exact Hwalk].
  assert (Hpositive : 0 < Z.of_nat len).
  { destruct chunk; cbv [width_bytes] in Hlen; lia. }
  assert (Hzero : bv_add_Z pa 0 = pa).
  { apply bv_eq. rewrite bv_add_Z_unsigned, Z.add_0_r.
    apply bv_wrap_small, bv_unsigned_in_range. }
  assert (Haddr : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. rewrite Z.sub_diag.
    apply bv_eq. rewrite bv_add_Z_unsigned, Z.add_0_r.
    apply bv_wrap_small, bv_unsigned_in_range. }
  unfold load_scalar_using. rewrite Hva.
  change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w)
    walk (LoadFault ExcLoadAccessFault va tlb')).
  rewrite Hactive, Hplan.
  replace (LoadFault ExcLoadAccessFault va tlb')
    with (LoadFault ExcLoadAccessFault (scalar_fault_address va pa pa) tlb') by now rewrite Haddr.
  rewrite <- (app_nil_r walk).
  eapply ScalarReadRangesAccessFault with (pa := pa) (attrs := pma_mmio_attrs).
  - exact Htranslate.
  - exact (scalar_clint_window_pma pa (Z.of_nat len) AccLoad Hpositive Hwindow (or_introl eq_refl)).
  - now right.
  - change (scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa len pma_mmio_attrs)
      [] (inr pa)).
    unfold scalar_physical_checks. rewrite Hodd. cbv beta iota zeta. fold chunk.
    assert (Hcount : (0 < len / width_bytes chunk)%nat).
    { apply Nat.div_str_pos. split; [destruct chunk; cbv [width_bytes]; lia|exact Hlen]. }
    destruct (len / width_bytes chunk)%nat as [|n] eqn:Hdiv; [lia|].
    try rewrite Hdiv.
    change (scalar_read_chunks []
      ((bv_add_Z pa 0, chunk, false) ::
       map (fun i => (bv_add_Z pa (Z.of_nat (i * width_bytes chunk)%nat), chunk, false))
         (seq 1 n)) [] (inr pa)).
    rewrite Hzero. apply ScalarReadDenied.
Qed.

Theorem scalar_exact_board_clint_translated_first_load_cases
    va pa w len second cs priv tlb tlb' walk sys sys' :
  let eff := effective_priv cs priv AccLoad in
  let chunk := scalar_uniform_width pa len in
  let suffix := if pmp_check (csr_pmp cs) eff pa chunk AccLoad
    then [scalar_clint_window_load_fault_txn pa chunk] else [] in
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  scalar_clint_window pa (Z.of_nat len) ->
  bus_txns_step bus walk sys sys' ->
  (load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk
      (LoadFault ExcLoadAccessFault va tlb') /\
    scalar_aligned_odd_range pa len = true) \/
  (load_scalar_using translate_addr_direct cfg cs priv [] tlb va w (walk ++ suffix)
      (LoadFault ExcLoadAccessFault va tlb') /\
    bus_txns_step bus suffix sys' sys' /\
    bus_txns_step bus (walk ++ suffix) sys sys') \/
  (w = W8 /\ len = 4%nat /\ bv_unsigned pa = 0x0200BFFC /\
    scalar_uniform_width pa len = W4 /\
    ~ scalar_clint_native_register_rejected pa W4 /\
    pmp_check (csr_pmp cs) eff pa W4 AccLoad = true).
Proof.
  intros eff chunk suffix Hactive Hplan Htranslate Hwindow Hwalk.
  assert (Hva : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate. }
  assert (Hlen : (1 <= len < width_bytes w)%nat).
  { pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)) as Hbound.
    unfold scalar_virtual_ranges in Hplan. cbn [andb] in Hplan.
    destruct (4096 - bv_unsigned va mod 4096 <? Z.of_nat (width_bytes w))
      eqn:Hspill; [|discriminate].
    apply Z.ltb_lt in Hspill.
    assert (Heq : Z.to_nat (4096 - bv_unsigned va mod 4096) = len) by congruence.
    apply (f_equal Z.of_nat) in Heq. rewrite Z2Nat.id in Heq by lia. lia. }
  pose proof (scalar_uniform_width_covers pa len) as Hcovers.
  change ((len / width_bytes chunk) * width_bytes chunk = len)%nat in Hcovers.
  assert (Hfits : (width_bytes chunk <= len)%nat).
  { destruct (Nat.le_gt_cases (width_bytes chunk) len) as [Hle | Hgt]; [exact Hle|].
    rewrite Nat.div_small in Hcovers by exact Hgt. lia. }
  assert (Hrange : scalar_clint_window pa (width_bytes_Z chunk)).
  { unfold scalar_clint_window, width_bytes_Z in *. lia. }
  destruct (scalar_aligned_odd_range pa len) eqn:Hodd.
  { left. split; [|reflexivity].
    exact (proj1 (scalar_clint_translated_first_load_nonstandard_fault va pa w len [second]
      cs priv tlb tlb' walk sys sys' Hva Hactive Hplan Htranslate Hwindow Hfits Hodd Hwalk)). }
  assert (Hstop : (pmp_check (csr_pmp cs) eff pa chunk AccLoad = true ->
          scalar_clint_native_register_rejected pa chunk) ->
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w (walk ++ suffix)
      (LoadFault ExcLoadAccessFault va tlb') /\
    bus_txns_step bus suffix sys' sys' /\ bus_txns_step bus (walk ++ suffix) sys sys').
  { intro Hreject. exact (scalar_clint_translated_first_load_access_fault va pa w len [second]
      cs priv tlb tlb' walk sys sys' Hva Hactive Hplan Htranslate Hwindow Hfits Hodd Hreject Hwalk). }
  right.
  destruct (pmp_check (csr_pmp cs) eff pa chunk AccLoad) eqn:Hallow.
  2: { left. apply Hstop. discriminate. }
  assert (Hdec : Decision (scalar_clint_native_register_rejected pa chunk))
    by (unfold scalar_clint_native_register_rejected; apply _).
  destruct Hdec as [Hreject | Haccept].
  { left. apply Hstop. intros _. exact Hreject. }
  right.
  pose proof (scalar_clint_native_load_target_of_decoder pa chunk Hrange Haccept) as Htarget.
  assert (Hword : chunk = W4).
  { assert (Hsmall : (len < 8)%nat) by (destruct w; cbv [width_bytes] in Hlen; lia).
    destruct chunk; cbn [scalar_clint_native_load_target] in Htarget; try contradiction.
    - reflexivity.
    - cbv [width_bytes] in Hfits. lia. }
  rewrite Hword in Hrange, Haccept, Hallow.
  change (scalar_uniform_width pa len = W4) in Hword.
  destruct (scalar_clint_translated_accepted_first_word cfg cs priv AccLoad tlb va w len second
    walk pa tlb' Hplan Htranslate Hword Hrange Haccept) as (Hw & Hfirst & Hpa).
  exact (conj Hw (conj Hfirst (conj Hpa (conj Hword (conj Haccept Hallow))))).
Qed.
