(** * Replay a permitted MRET or SRET from its actual typed retirement *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM Interface.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  HartStateEquiv PCBridge LrScEquiv PrivEquiv_MretSret ICacheBoundary
  ScalarAccessBoardReturn ScalarAccessReturnBody ScalarAccessReachableReturnProfile ScalarAccessBoardInitialBare
  ScalarAccessSourceBoardMacro ScalarAccessBoardControls ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardClockSchedule ScalarAccessBoardMachinePmmFramedChain ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaXret ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaMixedPendingInterruptReplay ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaMixedCompressedOutcomeReplay.
From RocqVMProofs.SailEquiv Require ActualResetRHart SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_observed_xret_kind (raw : word32) : option bool :=
  if bool_decide (raw = scalar_return_raw false) then Some false
  else if bool_decide (raw = scalar_return_raw true) then Some true
  else None.

Lemma scalar_observed_xret_kind_sound raw sret :
  scalar_observed_xret_kind raw = Some sret -> raw = scalar_return_raw sret.
Proof.
  unfold scalar_observed_xret_kind.
  destruct (bool_decide (raw = scalar_return_raw false)) eqn:HM.
  - intro Hkind. injection Hkind as <-. now apply bool_decide_eq_true in HM.
  - destruct (bool_decide (raw = scalar_return_raw true)) eqn:HS; [|discriminate].
    intro Hkind. injection Hkind as <-. now apply bool_decide_eq_true in HS.
Qed.

Theorem scalar_exact_board_reachable_observed_xret_round_with_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info sret :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let raw := ST.instr_info_instbits info in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  scalar_observed_xret_kind raw = Some sret ->
  scalar_exact_board_xret_permitted s sret ->
  waiting = false /\
  exists fetch_txns tlb ic,
    let h_read := set_icache (set_tlb h tlb) ic in
    let returned := scalar_return_hart h_read sret in
    let h' := set_csr returned (bump_counters true (hart_csr returned)) in
    let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
    ((exists result, fetch_instr_direct cfg h fetch_txns result) /\
      bus_txns_step bus fetch_txns (sys_ram sys) (sys_ram sys)) /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired fetch_txns) h' (sys_ram sys) /\
    sail_pc final = hart_pc returned /\
    hart_reservation h' = hart_reservation h /\
    R_sail_reservation (hart_reservation h) final /\
    hart_tlb h' = tlb /\ R_scalar_direct_translation_cache tlb final /\
    hart_icache h' = ic /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' final /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys' /\ scalar_board_controls_preserved s final.
Proof.
  intros initial raw Hboundary Hactual Hretired Htyped Hcompressed Hkind Hperm.
  pose proof Hboundary as ((Hreach & Hcoherent & Hrelated) & Hpmm).
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hrelated) as Hlookup.
  pose proof (ScalarAccessBoardExactPmaXret.scalar_exact_board_xret_permission_reflect h s sret
    (scalar_exact_boundary_hart _ _ _ _ Hrelated) Hperm) as Hallowed.
  pose proof Hreach as Hprofile. unfold scalar_board_reset_sys in Hprofile.
  destruct (reachable_hart_return_csrs board ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys 0%nat h Hprofile Hlookup)
    as (Hmpp & Hmpv & HU & HS & Hsd & Hmepc & Hsepc).
  assert (Hmret : sret = false ->
    hart_priv h = PrivM /\
    bv_extract 11 2 (csr_mstatus (hart_csr h)) <> Z_to_bv 2 2 /\
    bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
    bv_bit (csr_misa (hart_csr h)) 20 = true /\
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) /\
    epc_aligned (csr_misa (hart_csr h)) (csr_mepc (hart_csr h))).
  { intros ->. exact (conj Hallowed (conj Hmpp (conj Hmpv (conj HU (conj Hsd Hmepc))))). }
  assert (Hsret : sret = true ->
    (hart_priv h = PrivM \/
      (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit = false)) /\
    bv_bit (csr_misa (hart_csr h)) 18 = true /\
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) /\
    epc_aligned (csr_misa (hart_csr h)) (csr_sepc (hart_csr h))).
  { intros ->. exact (conj Hallowed (conj HS (conj Hsd Hsepc))). }
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches initial_ram disk sectors
    sys h s step_no waiting final final_mem trace info raw (conj Hreach (conj Hcoherent Hrelated))
    Hactual Hretired Htyped Hcompressed eq_refl)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & Htrace).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final final_mem trace
    Hrelated Hwait Hactual Hretired) as Hnone.
  rewrite (scalar_observed_xret_kind_sound raw sret Hkind) in Hmatching.
  destruct Hmatching as (Hsource_fetch & Hbus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) fetch_txns 4 (scalar_return_raw sret) _ tlb ic (sys_ram sys) ltac:(lia)
    Hcoherent Hsource_fetch Hbus) as [Hicache _].
  rewrite scalar_return_decode_source in Hsource_fetch.
  destruct (scalar_exact_board_xret_from_matched_fetch_with_controls 0x80000000 sys h s step_no
    sret tlb ic fetch_txns fetched t_fetch Hrelated Hwait Hnone Hsource_fetch Hbus Htrace
    (conj Hfetch (conj Hfetched_cache Hframe)) Hmret Hsret)
    as (expected & expected_trace & Hsource & Hrun & _ & Hpc & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (Hwaiting & Hend & Hmem & _).
  subst expected.
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (returned := scalar_return_hart h_read sret).
  set (h' := set_csr returned (bump_counters true (hart_csr returned))).
  assert (Hreservation : hart_reservation h' = hart_reservation h).
  { unfold h', returned, h_read, scalar_return_hart. destruct sret; reflexivity. }
  assert (Htlb : hart_tlb h' = tlb).
  { unfold h', returned, h_read, scalar_return_hart. destruct sret; reflexivity. }
  assert (Hic : hart_icache h' = ic).
  { unfold h', returned, h_read, scalar_return_hart. destruct sret; reflexivity. }
  split; [exact Hwaiting|].
  exists fetch_txns, tlb, ic.
  split.
  { split; [eexists; exact Hsource_fetch|exact Hbus]. }
  split; [exact Hsource|]. split; [exact Hpc|]. split; [exact Hreservation|].
  split.
  { rewrite <- Hreservation. exact (scalar_exact_boundary_reservation _ _ _ _ Hnext). }
  split; [exact Htlb|]. split.
  { rewrite <- Htlb. exact (scalar_exact_boundary_cache _ _ _ _ Hnext). }
  split; [exact Hic|]. split; [exact Hclock|]. split; [|exact (conj Hmem Hcontrols)].
  split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)].
  split.
  - destruct Hclock as [[Hschedule _ _] _].
    eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hnext].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    now rewrite Hic.
Qed.

Theorem scalar_exact_board_reachable_observed_xret_round `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info sret :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let raw := ST.instr_info_instbits info in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  scalar_observed_xret_kind raw = Some sret ->
  scalar_exact_board_xret_permitted s sret ->
  waiting = false /\
  exists fetch_txns tlb ic,
    let h_read := set_icache (set_tlb h tlb) ic in
    let returned := scalar_return_hart h_read sret in
    let h' := set_csr returned (bump_counters true (hart_csr returned)) in
    let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired fetch_txns) h' (sys_ram sys) /\
    sail_pc final = hart_pc returned /\
    hart_reservation h' = hart_reservation h /\
    R_sail_reservation (hart_reservation h) final /\
    hart_tlb h' = tlb /\ R_scalar_direct_translation_cache tlb final /\
    hart_icache h' = ic /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' final /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys' /\ scalar_board_controls_preserved s final.
Proof.
  intros initial raw
    Hboundary Hactual Hretired Htyped Hcompressed Hkind Hperm.
  destruct (scalar_exact_board_reachable_observed_xret_round_with_fetch
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info sret
    Hboundary Hactual Hretired Htyped Hcompressed Hkind Hperm)
    as (Hwaiting & fetch_txns & tlb & ic & _ & Hround).
  split; [exact Hwaiting|].
  exists fetch_txns, tlb, ic. exact Hround.
Qed.

Definition scalar_exact_board_observed_xret_input i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info sret,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      scalar_observed_xret_kind (ST.instr_info_instbits info) = Some sret /\
      scalar_exact_board_xret_permitted s sret.

Theorem scalar_exact_board_observed_xret_ram_outcome_matcher `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors scalar_exact_board_observed_xret_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & sret & Htyped &
    Hcompressed & Hkind & Hperm).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  assert (Hretired : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome.
    change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
    rewrite Hactive.
    exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))).
    exact (conj Htyped eq_refl). }
  destruct (scalar_exact_board_reachable_observed_xret_round initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info sret (conj Hinvariant Hpmm)
    Hrun Hretired ltac:(now rewrite Hactive) Hcompressed Hkind Hperm)
    as (_ & txns & tlb & ic & Hsource & _ & _ & _ & _ & _ & _ & Hclock & Hnext & Hmem & Hcontrols).
  eexists _, _, (mkHartMacroObservation HRetired txns).
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired). now rewrite Hexit.
  - exact Hclock.
  - exact (proj1 Hnext).
  - exact Hcontrols.
Qed.

Theorem scalar_exact_board_observed_xret_input_matcher `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_actual_macro_matcher initial_ram disk sectors scalar_exact_board_observed_xret_input.
Proof.
  exact (scalar_exact_board_actual_macro_matcher_of_ram_outcomes initial_ram disk sectors
    scalar_exact_board_observed_xret_input
    (scalar_exact_board_observed_xret_ram_outcome_matcher initial_ram disk sectors)).
Qed.
