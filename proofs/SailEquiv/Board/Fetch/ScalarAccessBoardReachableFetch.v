(** * Fetch at a reachable fixed scalar-board boundary *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  FenceEquiv JumpAlignment MachineRegisterEquiv SailPostlude
  ScalarAccessBoardMisaProfile ScalarAccessBoardClockMisaProfile
  BoardCurrentPcAlignment ActualResetRHart ScalarAccessBoardInitialBare
  ScalarAccessBoardBoundary ScalarAccessBoardReachableProfile PmpAddressPreservation
  ScalarAccessBoardControls ScalarAccessDirectTranslationCache ScalarAccessBoardTranslationProfile
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessBoardFetchTotal ScalarAccessBoardFetchReplay ScalarAccessSourceRamTrace.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_pc_half_alignment_of_bit0_clear (pc : vaddr) :
  bv_bit pc 0 = false -> is_aligned pc W2 = true.
Proof.
  intro Hbit. unfold is_aligned. apply bool_decide_true.
  change (bv_unsigned pc mod 2 = 0).
  change (Z.testbit (bv_unsigned pc) 0 = false) in Hbit.
  rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 1 0) in Hbit by lia.
  change (Z.testbit (bv_unsigned pc mod 2) 0 = false) in Hbit.
  pose proof (Z.mod_pos_bound (bv_unsigned pc) 2 ltac:(lia)) as Hr.
  assert (Hcases : bv_unsigned pc mod 2 = 0 \/ bv_unsigned pc mod 2 = 1) by lia.
  destruct Hcases as [Hzero|Hone]; [exact Hzero|].
  now rewrite Hone in Hbit.
Qed.

Theorem scalar_sail_board_reachable_fetch_callback `{FloatOps} initial_ram disk sectors sys h s :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let cfg := board_to_platform_cfg board 0 in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after) sys0 sys ->
  R_scalar_board_reachable_profile sys h s ->
  hart_icache h = ∅ ->
  exists txns source result final_tlb,
    Forall scalar_ram_load_store_success txns /\
    scalar_board_fetch_agrees final_tlb source result /\
    forall sampled,
      R_hart h sampled ->
      R_scalar_direct_translation_cache (hart_tlb h) sampled ->
      scalar_board_sv39_controls sampled ->
      fetch_instr_direct cfg h txns source /\
      bus_txns_step bus txns ram ram /\
      exists fetched trace,
        sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
          (sampled, mem) result (fetched, mem) trace /\
        R_hart (set_tlb h final_tlb) fetched /\
        R_scalar_direct_translation_cache final_tlb fetched /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled).
Proof.
  intros board sys0 cfg ram mem bus Hreach Hprofile Hempty.
  pose proof (proj1 (proj1 Hprofile)) as Hboundary.
  pose proof (scalar_boundary_hart0 _ _ _ Hboundary) as Hlookup.
  unfold sys0, scalar_board_reset_sys in Hreach.
  destruct (reachable_scalar_board_hart_profile 0x80000000 ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys h Hreach Hlookup) as (_ & Hpaging & Hsatp & _ & Hpmp).
  destruct (reachable_board_current_pc_bit0_clear board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys eq_refl Hreach) as [_ Hpc].
  destruct (scalar_sail_board_fetch_total_callback 0%nat h (sys_rom sys) ram
    Hpaging Hsatp Hpmp Hempty
    (scalar_pc_half_alignment_of_bit0_clear (hart_pc h) (Hpc 0%nat h Hlookup)))
    as (txns & source & result & final_tlb & Htrace & Hshape & Hfetch).
  exists txns, source, result, final_tlb. split; [exact Htrace|]. split; [exact Hshape|].
  intros sampled Hhart Hcache Hcontrols.
  assert (Hc : sail_misa_c_enabled sampled).
  { change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg sampled) = Z_to_bv 1 1).
    pose proof (scalar_board_reachable_profile_misa sys h s Hprofile) as Hmisa.
    change (ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa) in Hmisa.
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hhart)).
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _
      (scalar_boundary_hart_related _ _ _ Hboundary))) in Hmisa.
    rewrite Hmisa. apply bv_eq. reflexivity. }
  exact (Hfetch sampled Hhart Hcache Hcontrols Hc).
Qed.

Theorem scalar_sail_board_reachable_fetch `{FloatOps} initial_ram disk sectors sys h s :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let cfg := board_to_platform_cfg board 0 in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after) sys0 sys ->
  R_scalar_board_reachable_profile sys h s ->
  hart_icache h = ∅ ->
  exists txns source result final_tlb fetched trace,
    fetch_instr_direct cfg h txns source /\
    bus_txns_step bus txns ram ram /\
    Forall scalar_ram_load_store_success txns /\
    scalar_board_fetch_agrees final_tlb source result /\
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) result (fetched, mem) trace /\
    R_hart (set_tlb h final_tlb) fetched /\
    R_scalar_direct_translation_cache final_tlb fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board sys0 cfg ram mem bus Hreach Hprofile Hempty.
  destruct (scalar_sail_board_reachable_fetch_callback initial_ram disk sectors sys h s
    Hreach Hprofile Hempty) as (txns & source & result & final_tlb & Htrace & Hshape & Hfetch).
  pose proof (proj1 (proj1 Hprofile)) as Hboundary.
  destruct (Hfetch s (scalar_boundary_hart_related _ _ _ Hboundary)
    (scalar_boundary_direct_cache _ _ _ Hboundary) (scalar_boundary_controls _ _ _ Hboundary))
    as (Hsource & Hbus & fetched & trace & Hsail & Hhart & Hcache & Hframe).
  exists txns, source, result, final_tlb, fetched, trace.
  exact (conj Hsource (conj Hbus (conj Htrace (conj Hshape
    (conj Hsail (conj Hhart (conj Hcache Hframe))))))).
Qed.
