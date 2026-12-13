(** * Direct cache state after successful scalar retirement and clock *)
From Stdlib Require Import ZArith.
From SailStdpp Require Import Values.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge FenceEquiv
  ClockBridge TryStepSuccess XRegBridge ScalarAccessLoadState
  ScalarAccessBoardPostlude ScalarAccessDirectTranslationCache
  ScalarAccessDirectTlbFill ScalarAccessDirectTlbLookup
  Sv39EquivTlbInvariant Sv39EquivTranslateHit.

Open Scope Z_scope.

Lemma scalar_direct_cache_lookup_frame tlb s s' :
  ST.register_lookup sail_tlb_reg s' = ST.register_lookup sail_tlb_reg s ->
  R_scalar_direct_translation_cache tlb s ->
  R_scalar_direct_translation_cache tlb s'.
Proof.
  intros Htlb [[Hentry Hvalid] Hslots Hsources Hunique Hpure].
  unfold sail_tlb_reg in Htlb.
  constructor.
  - split.
    + unfold R_sv39_tlb. now rewrite Htlb.
    + change (forall slot sent, 0 <= slot < 64 ->
        vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s') slot = Some sent ->
        ST.TLB_Entry_stage sent = ST.S_Stage ->
        pte_is_valid_shape (ST.TLB_Entry_pte sent) = true /\
        pte_is_leaf (ST.TLB_Entry_pte sent) = true /\
        (pte_G (ST.TLB_Entry_pte sent) = true -> ST.TLB_Entry_global sent = true)).
      now rewrite Htlb.
  - unfold R_sv39_direct_tlb_slots. now rewrite Htlb.
  - unfold R_sv39_direct_tlb_sources. now rewrite Htlb.
  - exact Hunique.
  - unfold R_sv39_s_stage_pure. now rewrite Htlb.
Qed.

Lemma scalar_ram_store_clock_preserves_direct_cache tlb s :
  R_scalar_direct_translation_cache tlb s ->
  R_scalar_direct_translation_cache tlb (tick_clock_state (successful_try_step_state s)).
Proof.
  apply scalar_direct_cache_lookup_frame.
  rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
  reflexivity.
Qed.

Lemma scalar_ram_load_clock_preserves_direct_cache tlb s rd value :
  R_scalar_direct_translation_cache tlb s ->
  R_scalar_direct_translation_cache tlb
    (tick_clock_state (successful_try_step_state (sail_xwrite s rd value))).
Proof.
  intro Hcache. apply scalar_ram_store_clock_preserves_direct_cache.
  apply (scalar_direct_cache_lookup_frame tlb s).
  - unfold sail_tlb_reg.
    rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate). reflexivity.
  - exact Hcache.
Qed.
