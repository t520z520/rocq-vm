(** * Actual FENCE.I with arbitrary fields at exact board reset *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv PCBridge WfiEquiv_ActiveBody
  IrqEquivTimerProfile IrqEquivSelect IrqEquivUpdateFull ScalarAccessUpdateMip MacroSchedule SailBoardInputs
  BareFetch ICacheBoundary BoardMmioTrace ScalarAccessSourceRamTrace
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaAlignedFetch
  ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro ScalarAccessBoardControls
  IrqEquivSourceMipBridge SailIrqUpdate BoundaryOutcomeAgreement
  ScalarAccessBareTranslation ScalarAccessPaging ScalarAccessSampledNoIrq
  ScalarPagingProfilePreservation SatpModePreservation PmpAddressPreservation Sv39EquivPmpScan.

From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import MemComposition ScalarAccessBoardFetchReplay
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFence ScalarAccessBoardFenceIFieldsDecode
  ScalarAccessBoardFenceIEncoding ScalarAccessBoardFenceIGeneratedDecode ScalarAccessBoardFenceIDecodeComplete.
From RocqVM.ISA Require Import Ast Decode.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_fencei_raw_round `{FloatOps} ram disk sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let handle := sail_scalar_physical_effects board in
  let raw := ram_word32 ram (hart_pc h) in
  decode32 raw = Some I_FenceI ->
  exists sys' h' final trace fetch_txns,
    sail_macro_step handle 0 false (fun _ => true) s mem false final mem trace /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      h ram (mkHartMacroObservation HRetired fetch_txns) h' ram /\
    sail_macro_observes_hart_outcome handle 0 false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board 0 sys h s sys' h' final /\
    R_scalar_exact_board_boundary 0x80000000 sys' h' final /\
    scalar_board_controls_preserved s final /\
    board_mmio_trace board fetch_txns = [] /\
    hart_icache h' = ∅ /\
    hart_pc h' = bv_add_Z (hart_pc h) 4.
Proof.
  intros board cfg sys h s mem handle raw Hdecode.
  set (imm := bv_extract 20 12 raw).
  set (rs := bv_extract 15 5 raw).
  set (rd := bv_extract 7 5 raw).
  pose proof (proj1 (scalar_fencei_source_decode_iff_fields raw) Hdecode) as Hraw.
  change (raw = scalar_fencei_fields_word imm rs rd) in Hraw.
  set (sampled := sample_retirement_state (sail_mip_before_callback s)).
  assert (Hsize : 4 <= 0x80000000 <= 0x80000000) by lia.
  assert (Hsize' : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors Hsize) as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  pose proof (scalar_board_reset_pending_interrupt_none 0x80000000 ram disk sectors) as Hnone.
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s 0 false Hboundary)
    as (_ & _ & _ & Hsample & Hcache & Hcontrols & _ & _).
  assert (Hpaging : hart_scalar_paging_profile h) by apply reset_hart_scalar_paging_profile.
  assert (Hsatp : hart_satp_mode_legal h) by apply reset_hart_satp_mode_legal.
  assert (Hpmp : sv39_pmp_addresses_legal (csr_pmp (hart_csr h))) by apply reset_hart_pmp_addresses_legal.
  pose proof (scalar_paging_registers_from_hart h sampled (hart_priv h)
    Hsample Hpaging Hsatp) as Htranslation_profile.
  assert (Hbare : translation_active (hart_csr h) (hart_priv h) = false) by reflexivity.
  destruct (sail_scalar_translate_bare board (hart_csr h) (hart_priv h) (hart_pc h)
      (ST.InstructionFetch tt) sampled mem Htranslation_profile Hbare eq_refl)
    as (t_translate & Htranslate).
  assert (Hword : bv_extract 0 2 (ram_word32 ram (hart_pc h)) = Z_to_bv 2 3).
  { change (bv_extract (0+0) 2 raw = Z_to_bv 2 3).
    pose proof (proj1 (scalar_fencei_fields_projections imm rs rd)) as Hopcode.
    rewrite <- (MemComposition.bv_extract_extract 0 2 0 7 32 raw ltac:(lia)).
    rewrite Hraw at 1. rewrite Hopcode. apply bv_eq. vm_compute. reflexivity. }
  assert (Hsource_translation : translate_addr_direct (board_to_platform_cfg board 0)
    (hart_csr h) (hart_tlb h) (hart_priv h) AccFetch (hart_pc h) [] (TransOk (hart_pc h) (hart_tlb h))).
  { apply TransDirect_Bare. exact Hbare. }
  assert (Hcoherent : icache_byte_matches_ram ram (hart_icache h)) by apply icache_byte_matches_ram_empty.
  destruct (scalar_exact_board_coherent_aligned_fetch32 0x80000000 h sampled sampled
    (sys_rom sys) ram (hart_pc h) (hart_tlb h) [] false false t_translate
    Hsize' Hsample Hcache Hsample Hcache (fun _ _ => eq_refl)
    (scalar_exact_board_sv39_pma _ _ Hcontrols) (scalar_exact_board_sv39_htif _ _ Hcontrols)
    Hpmp scalar_board_reset_pc_aligned Hword Hsource_translation ltac:(constructor)
    Htranslate (scalar_board_reset_pc_in_ram 0x80000000 Hsize) eq_refl Hcoherent
    ltac:(discriminate) ltac:(discriminate))
    as (Hsource_fetch & Hbus & _ & t_fetch & Hfetch & Hfetched & Hfetched_cache & Hframe).
  match type of Hsource_fetch with
  | fetch_instr_direct _ _ ?txns (FetchOk _ _ _ _ ?ic) =>
    set (fetch_txns := txns) in *; set (filled := ic) in *
  end.
  assert (Hmatching : scalar_exact_board_fetch_match h sampled (sys_rom sys) ram fetch_txns
    (FetchOk 4 raw (decode32 raw) (hart_tlb h) filled) (ST.F_Base raw) (hart_tlb h) sampled t_fetch).
  { unfold scalar_exact_board_fetch_match. cbn zeta.
    split; [exact Hsource_fetch|]. split; [exact Hbus|]. split; [constructor|].
    exact (conj Hfetch (conj Hfetched (conj Hfetched_cache Hframe))). }
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hbus) as Hsafe.
  assert (Hrequests : scalar_ram_macro_requests board fetch_txns).
  { eapply scalar_successful_ram_transactions_routable; eassumption. }
  assert (Hrange : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_txns).
  { eapply Forall_impl; [|exact Hrequests]. intros t Hreq. exact (proj1 Hreq). }
  rewrite Hraw, scalar_fencei_fields_source_decode in Hmatching.
  assert (Hbody : forall b state memory, exists run_trace,
      sail_run (sail_scalar_physical_effects b)
        (Sail.execute (scalar_fencei_fields_instruction imm rs rd))
        (state, memory) Sail.RETIRE_SUCCESS (state, memory) run_trace).
  { intros b state memory. eexists.
    change (Sail.execute (scalar_fencei_fields_instruction imm rs rd)) with
      (Sail.execute_FENCEI imm (ST.Regidx rs) (ST.Regidx rd)).
    unfold Sail.execute_FENCEI, ST.Defs.sail_barrier.
    econstructor; [reflexivity|constructor]. }
  destruct (ScalarAccessBoardExactPmaFence.scalar_exact_board_fence_retire_from_fetch
    (scalar_fencei_fields_word imm rs rd) I_FenceI _
    (scalar_fencei_generated_fields_decode imm rs rd) Hbody sys h s 0 (hart_tlb h) filled ∅
    fetch_txns sampled t_fetch Hboundary eq_refl Hnone Hmatching
    ltac:(intro Hsource; eapply StepUsing_FenceI;
      [ exact (proj1 scalar_board_reset_hart_quiescent)
      | exact Hnone
      | exact Hsource
      | exact (proj1 (proj2 scalar_board_reset_hart_quiescent)) ]) Hsafe)
    as (final & trace & Hsource & Hrun & Hlabel & Hclock & Hnext & Hcontrols').
  do 2 eexists. exists final, trace, fetch_txns.
  split; [exact Hrun|]. split; [exact Hsource|]. split; [exact Hlabel|].
  split; [exact Hclock|]. split; [exact Hnext|]. split; [exact Hcontrols'|].
  split; [exact (sail_board_ram_traffic_projects_empty 0x80000000 fetch_txns Hrange)|].
  split; reflexivity.
Qed.
