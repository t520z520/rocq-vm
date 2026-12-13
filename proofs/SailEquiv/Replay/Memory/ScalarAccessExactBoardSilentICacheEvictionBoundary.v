(** Exact reset-reachable boundary transport across a silent I-cache subset eviction.
    *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Hart CSR FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv
  ScalarAccessSourceBoardMacro ScalarAccessBoardBoundary
  ScalarAccessBoardICacheEviction ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ICacheBoundary
  BoardMisaPreservation ScalarAccessBoardInitialBare
  SailBoardInputs WfiBoundary LrScEquiv ScalarAccessUpdateMip
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslationReflect.

From RocqVMProofs.SailEquiv Require Import ICacheCoherentSubset.

Import ListNotations.
Open Scope Z_scope.

Section ExactEviction.
Context `{FloatOps}.

(** The equation gives equality of all HartState fields except the I-cache:
    [h' = set_icache h cache]. *)
Theorem scalar_exact_board_boundary_icache_endpoint_transport
    ram_size sys h h' s cache :
  R_scalar_exact_board_boundary ram_size sys h s ->
  h' = set_icache h cache ->
  R_scalar_exact_board_boundary ram_size
    (scalar_source_board h' sys (sys_ram sys)) h' s.
Proof.
  intros Hboundary Hsame. subst h'.
  set (sys' := scalar_source_board (set_icache h cache) sys (sys_ram sys)).
  constructor.
  - intros hid Hhid.
    unfold sys', scalar_source_board. cbn [sys_harts].
    rewrite lookup_insert_ne by congruence.
    exact (scalar_exact_boundary_single_hart _ _ _ _ Hboundary hid Hhid).
  - unfold sys', scalar_source_board. cbn [sys_harts]. apply lookup_insert_eq.
  - change (hart_sbuf h = []).
    exact (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary).
  - apply scalar_icache_eviction_preserves_hart_relation.
    exact (scalar_exact_boundary_hart _ _ _ _ Hboundary).
  - destruct (scalar_exact_boundary_devices _ _ _ _ Hboundary)
      as [Hclint Hsig]. constructor; assumption.
  - change (R_scalar_direct_translation_cache (hart_tlb h) s).
    exact (scalar_exact_boundary_cache _ _ _ _ Hboundary).
  - exact (scalar_exact_boundary_controls _ _ _ _ Hboundary).
  - change (scalar_mip_software_frame (hart_csr h) s).
    exact (scalar_exact_boundary_software_mip _ _ _ _ Hboundary).
  - change (R_wfi_boundary h s).
    exact (scalar_exact_boundary_wait _ _ _ _ Hboundary).
  - change (R_sail_reservation (hart_reservation h) s).
    exact (scalar_exact_boundary_reservation _ _ _ _ Hboundary).
  - exact (scalar_exact_boundary_clock _ _ _ _ Hboundary).
  - unfold sys_misa_profile, sys_misa_hart_map.
    intros hid hh Hlookup.
    unfold sys', scalar_source_board in Hlookup. cbn [sys_harts] in Hlookup.
    apply lookup_insert_Some in Hlookup.
    destruct Hlookup as [[_ Heq] | [_ Hlookup]].
    + subst hh.
      change (csr_misa (hart_csr (set_icache h cache)) = rva20s64_misa).
      cbn [set_icache].
      pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hhart0.
      exact (scalar_exact_boundary_misa _ _ _ _ Hboundary 0%nat h Hhart0).
    + exact (scalar_exact_boundary_misa _ _ _ _ Hboundary hid hh Hlookup).
  - exact (scalar_exact_boundary_mhartid _ _ _ _ Hboundary).
Qed.

Local Definition exact_board := sail_rva20s64_board_config 0x80000000.

Theorem scalar_exact_board_fetch_fault_invariant_after_coherent_icache_eviction
    initial_ram disk sectors sys h s cache :
  let h0 := set_icache h cache in
  let sys0 := scalar_source_board h0 sys (sys_ram sys) in
  clos_refl_trans SysState (fun before after => exists event, sys_step exact_board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  cache ⊆ hart_icache h ->
  icache_byte_matches_ram (sys_ram sys) cache ->
  sys_step exact_board sys EvSilent sys0 /\
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys0 h0 s.
Proof.
  intros h0 sys0 Hreach Hboundary Hsubset Hcoherent.
  assert (Hstep : sys_step exact_board sys EvSilent sys0).
  {
    unfold sys0, scalar_source_board.
    eapply Sys_HartInternal with (hid := 0%nat) (h := h).
    - exact (scalar_exact_boundary_hart0 _ _ _ _ Hboundary).
    - change (hart_step_direct (board_to_platform_cfg exact_board 0)
        (derive_irqs exact_board sys 0) (clint_mtime (sys_clint sys))
        h HInternal (set_icache h cache)).
      exact (@StepUsing_ICacheEvict H translate_addr_direct HartEvent
        (fun _ ev => ev) (board_to_platform_cfg exact_board 0)
        (derive_irqs exact_board sys 0) (clint_mtime (sys_clint sys))
        h cache Hsubset).
  }
  split; [exact Hstep|].
  unfold scalar_exact_board_fetch_fault_invariant in *.
  split.
  - eapply rt_trans with (y := sys); [exact Hreach|].
    apply rt_step. now exists EvSilent.
  - split.
    + exact Hcoherent.
    + exact (scalar_exact_board_boundary_icache_endpoint_transport
        0x80000000 sys h h0 s cache Hboundary eq_refl).
Qed.

Theorem scalar_exact_board_fetch_fault_invariant_after_icache_eviction
    initial_ram disk sectors sys h s cache :
  let h0 := set_icache h cache in
  let sys0 := scalar_source_board h0 sys (sys_ram sys) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  cache ⊆ hart_icache h ->
  sys_step exact_board sys EvSilent sys0 /\
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys0 h0 s.
Proof.
  intros h0 sys0 (Hreach & Hcoherent & Hboundary) Hsubset.
  apply scalar_exact_board_fetch_fault_invariant_after_coherent_icache_eviction;
    [exact Hreach|exact Hboundary|exact Hsubset|].
  intros pa b Hlookup. apply Hcoherent.
  eapply lookup_weaken; eauto.
Qed.

(** A committed write may invalidate cached bytes. A silent eviction
    keeps every byte still equal to RAM and restores the fetch invariant. *)
Theorem scalar_exact_board_repair_icache
    initial_ram disk sectors sys h s :
  let cache := icache_coherent_subset (sys_ram sys) (hart_icache h) in
  let h0 := set_icache h cache in
  let sys0 := scalar_source_board h0 sys (sys_ram sys) in
  clos_refl_trans SysState (fun before after => exists event, sys_step exact_board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  sys_step exact_board sys EvSilent sys0 /\
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys0 h0 s.
Proof.
  intros cache h0 sys0 Hreach Hboundary.
  destruct (icache_coherent_subset_sound (sys_ram sys) (hart_icache h))
    as (Hsubset & Hcoherent).
  exact (scalar_exact_board_fetch_fault_invariant_after_coherent_icache_eviction
    initial_ram disk sectors sys h s cache Hreach Hboundary Hsubset Hcoherent).
Qed.

End ExactEviction.
