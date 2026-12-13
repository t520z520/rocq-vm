(** * Classify paged stores whose first fragment lies in the CLINT aperture *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNarrowSplitStoreClassify
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstWord
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRange ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeNonstandard.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_first_store_cases
    va pa w len second (source : word64) cs priv tlb tlb' walk sys sys_walk :
  let eff := effective_priv cs priv AccStore in
  let chunk := scalar_uniform_width pa len in
  let offset i := bv_add_Z pa (Z.of_nat (i * width_bytes chunk)%nat) in
  let payload := le_bytes_to_word64 (firstn (width_bytes chunk) (firstn len (word_to_le_bytes w source))) in
  let txn := (BusStore pa chunk payload, BusFault) in
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  scalar_clint_window pa (Z.of_nat len) ->
  bus_txns_step bus walk sys sys_walk ->
  (exists fault suffix,
    (suffix = [] \/ (fault = va /\ suffix = [txn])) /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
      (walk ++ suffix) (StoreFault ExcStoreAccessFault fault [] tlb') /\
    bus_txns_step bus (walk ++ suffix) sys sys_walk) \/
  (w = W8 /\ len = 4%nat /\ bv_unsigned pa = 0x0200BFFC /\
    scalar_uniform_width pa len = W4 /\
    ~ scalar_clint_native_register_rejected pa W4 /\
    pmp_check (csr_pmp cs) eff pa W4 AccStore = true).
Proof.
  intros eff chunk offset payload txn Hactive Hplan Htranslate Hwindow Hwalk.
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
  destruct (scalar_aligned_odd_range pa len) eqn:Hodd.
  { left. exists va, []. rewrite app_nil_r. split; [now left|].
    exact (scalar_exact_board_clint_translated_first_store_range_nonstandard
      va pa w len [second] source cs priv tlb tlb' walk sys sys_walk
      Hva Hactive Hplan Htranslate Hwalk ltac:(lia) Hwindow Hodd). }
  set (allowed := fun i => pmp_check (csr_pmp cs) eff (offset i) chunk AccStore).
  destruct (ScalarAccessBoardExactPmaClintNarrowSplitStoreClassify.scalar_split_store_permission_cases
    allowed (len / width_bytes chunk)) as [Hallow | (denied & Hidx & Hdeny & Hbefore)].
  2: { left. exists (scalar_fault_address va pa (offset denied)), [].
    rewrite app_nil_r. split; [now left|].
    exact (scalar_exact_board_clint_translated_first_store_range_pmp_denied
      va pa w len [second] denied source cs priv tlb tlb' walk sys sys_walk
      Hva Hactive Hplan Htranslate Hwalk ltac:(lia) Hwindow Hodd Hidx Hbefore Hdeny). }
  assert (Hdec : Decision (scalar_clint_native_register_rejected pa chunk))
    by (unfold scalar_clint_native_register_rejected; apply _).
  destruct Hdec as [Hreject | Haccept].
  { left. exists va, [txn]. split; [now right|].
    exact (scalar_exact_board_clint_translated_first_store_range_device_rejected
      va pa w len [second] source cs priv tlb tlb' walk sys sys_walk
      Hva Hactive Hplan Htranslate Hwalk Hwindow Hfits Hodd Hreject Hallow). }
  right.
  assert (Hrange : scalar_clint_window pa (width_bytes_Z chunk)).
  { unfold scalar_clint_window, width_bytes_Z in *. lia. }
  assert (Hword : chunk = W4).
  { assert (Hsmall : (len < 8)%nat) by (destruct w; cbv [width_bytes] in Hlen; lia).
    pose proof (scalar_clint_window_native_register_rejection pa chunk Hrange) as Hreject.
    destruct chunk; cbn in Hreject.
    - exfalso. apply Haccept, Hreject, I.
    - exfalso. apply Haccept, Hreject, I.
    - reflexivity.
    - cbv [width_bytes] in Hfits. lia. }
  assert (Hallow0 : pmp_check (csr_pmp cs) eff pa chunk AccStore = true).
  { assert (Hcount : (0 < len / width_bytes chunk)%nat).
    { apply Nat.div_str_pos. split; [destruct chunk; cbv [width_bytes]; lia|exact Hfits]. }
    pose proof (Hallow 0%nat Hcount) as Hpermission.
    unfold allowed, offset in Hpermission. cbn [Nat.mul Z.of_nat] in Hpermission.
    now rewrite bv_add_Z_0 in Hpermission. }
  rewrite Hword in Hrange, Haccept, Hallow0.
  change (scalar_uniform_width pa len = W4) in Hword.
  destruct (scalar_clint_translated_accepted_first_word cfg cs priv AccStore tlb va w len second
    walk pa tlb' Hplan Htranslate Hword Hrange Haccept) as (Hw & Hfirst & Hpa).
  exact (conj Hw (conj Hfirst (conj Hpa (conj Hword (conj Haccept Hallow0))))).
Qed.
