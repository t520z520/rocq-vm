(** Recover the exact C.ADDI RAM schedule from a typed retirement observation
    and an independently routed source event. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators Program.Equality.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart FloatOps Decode Ast.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailPhysicalBus SailScalarPhysicalBus
  SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge HartStateEquiv
  RamChunks XRegBridge IrqEquivTimerProfile PmpEquiv Sv39EquivPmpScan
  MemComposition ScalarAccessPointerMask ScalarAccessPaging ScalarMstatusModePreservation
  ScalarAccessBoardScalarSetup ScalarAccessAlignedRange ScalarAccessUpdateMip
  SailBoardInputs IrqEquivUpdateFull FenceEquiv ICacheBoundary
  ScalarAccessTranslatedAlignment ScalarAccessSourceTranslation
  ScalarAccessBoardSourceWalk ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessBoardControls ScalarAccessBoardSoftwareMip ScalarAccessBoardTranslationProfile
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardMisaProfile ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardReservationProfile ScalarAccessBoardPostlude
  TryStepSuccess PrivEquiv_MretSretMacro LrScEquiv WfiBoundary ScalarPagingProfilePreservation
  SatpModePreservation Sv39EquivWalkBody ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaAlignedLoad
  ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchCoherence.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaActualBaseFetchMatchLean
  ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardSourceFetchTotal ScalarAccessSourceFetchICacheDeterminism
  ScalarAccessSourceEmptyBufferMacro MacroSchedule SailMacroOutcome SailRunDeterminism
  SailMacroTickResult ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRetiredFetchWitness ScalarAccessBoardExactPmaRetiredBaseFetchFocused
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaObservedCAddi
  ScalarAccessBoardDispatchRvcWrite
  ScalarAccessExactBoardGeneratedCAddiServedRound ScalarAccessExactBoardRetiredBusLowBound
  ScalarAccessSourceRoutedCAddiClassifier RvcDecode RvcAddiComposition DecodedBaseALU.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.

Section ObservedCAddiServedLowBound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition req_addr := ScalarAccessExactBoardRetiredBusLowBound.req_addr.

Local Lemma observed_caddi_sext64_injective (x y : bv 12) :
  sext64 x = sext64 y -> x = y.
Proof.
  intro Heq. apply bv_eq_signed.
  pose proof (f_equal bv_signed Heq) as Hsigned.
  unfold sext64 in Hsigned.
  rewrite (bv_sign_extend_signed 64 x) in Hsigned by lia.
  rewrite (bv_sign_extend_signed 64 y) in Hsigned by lia.
  exact Hsigned.
Qed.

Theorem scalar_exact_board_observed_c_addi_served_round_low_bound
    i sys sysbody h s waiting final final_mem trace info (half : word16)
    event_txns source_boundary :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  input_exit_wait i = false /\ macro_ticks_once i /\
    sail_macro_observes_hart_outcome handle (input_step_no i) false s
      (memory sys) waiting trace HRetired ->
  sail_macro_observation handle (input_step_no i) false initial
    s (memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = true ->
  ST.instr_info_instbits info = zext32 half ->
  bv_extract 0 2 half = Z_to_bv 2 1 ->
  bv_extract 13 3 half = Z_to_bv 3 0 ->
  bv_extract 7 5 half <> rvc_x0 ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i)
    (input_tick i) s (memory sys) waiting final final_mem trace ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h (HRetired, HBus event_txns) source_boundary ->
  bus_txns_step route event_txns sys sysbody ->
  Forall (fun txn => 0x80000000 <= bv_unsigned (req_addr (fst txn))) event_txns ->
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 0x80000000 pa W2 = true) ->
  (forall txns result s1,
    fetch_instr_direct cfg h txns result ->
    bus_txns_step route txns sys s1 ->
    bus_txns_step ram_bus txns (sys_ram sys) (sys_ram sys) /\ s1 = sys) ->
  exists sys1, waiting = false /\ final_mem = memory sys1 /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s waiting
      sys1 source_boundary final trace (mkHartMacroObservation HRetired event_txns).
Proof.
  intros initial Hinv (Hexit & Htick & Hretired) Htyped Hcompressed Hbits Hq Hfunct Hrd
    Hrun Hstep Hroute Hlowbound Hrange Hreflect.
  pose proof (sail_macro_step_preserves_policy_at_result
    handle (input_step_no i) (input_exit_wait i) (input_tick i) (fun _ => true)
    s (memory sys) waiting final final_mem trace (Htick waiting) Hrun) as Hnormalized.
  rewrite Hexit in Hnormalized.
  assert (Hfields : forall observed_info,
      sail_macro_observation handle (input_step_no i) false initial s
        (memory sys) waiting trace
        (observe_sail_macro_outcome initial false waiting
          (ST.Step_Execute (ST.Retire_Success tt, observed_info))) ->
      ST.instr_info_compressed observed_info = true /\
        forall raw : word16, ST.instr_info_instbits observed_info = bv_zero_extend 32 raw ->
          bv_extract 0 2 raw = Z_to_bv 2 1 /\
          bv_extract 13 3 raw = Z_to_bv 3 0 /\ bv_extract 7 5 raw <> rvc_x0).
  { intros observed_info typed_observed. split.
    - pose proof (sail_macro_observation_unique handle (input_step_no i) false (fun _ => true)
        initial s (memory sys) waiting final final_mem trace waiting final final_mem trace
        Hnormalized Hnormalized _ _ typed_observed Htyped) as Heq.
      pose proof (f_equal smo_raw_step Heq) as Heq'.
      change (ST.Step_Execute (ST.Retire_Success tt, observed_info) =
        ST.Step_Execute (ST.Retire_Success tt, info)) in Heq'.
      inversion Heq'; subst; exact Hcompressed.
    - intros raw Hraw.
      pose proof (sail_macro_observation_unique handle (input_step_no i) false (fun _ => true)
        initial s (memory sys) waiting final final_mem trace waiting final final_mem trace
        Hnormalized Hnormalized _ _ typed_observed Htyped) as Heq.
      pose proof (f_equal smo_raw_step Heq) as Heq'.
      change (ST.Step_Execute (ST.Retire_Success tt, observed_info) =
        ST.Step_Execute (ST.Retire_Success tt, info)) in Heq'.
      inversion Heq'; subst observed_info.
      pose proof (f_equal (fun w : word32 => bv_unsigned w)
        (eq_trans (eq_sym Hraw) Hbits)) as Hvalue.
      unfold zext32 in Hvalue.
      assert (Hraw_eq : raw = half).
      { apply bv_eq. now rewrite !bv_zero_extend_unsigned in Hvalue by
          (change (16 <= 32)%N; lia). }
      subst raw. repeat split; assumption. }
  destruct (scalar_exact_board_reachable_observed_c_addi_retires
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    Hinv Hnormalized Hretired Hfields)
    as (observed_info & actual_half & fetch_txns & tlb & ic & body & actual_rd & Hobservation & _ & Hactual_bits & Hfetch & Hclock & Hmacro & Hfinal & Hwait & Hmem & Hcontrols).
  pose proof (sail_macro_observation_unique handle (input_step_no i) false (fun _ => true)
    initial s (memory sys) waiting final final_mem trace waiting final final_mem trace
    Hnormalized Hnormalized _ _ Hobservation Htyped) as Hselected.
  pose proof (f_equal smo_raw_step Hselected) as Hstep_eq.
  change (ST.Step_Execute (ST.Retire_Success tt, observed_info) =
    ST.Step_Execute (ST.Retire_Success tt, info)) in Hstep_eq.
  inversion Hstep_eq; subst observed_info.
  assert (Hhalf : actual_half = half).
  { apply bv_eq. pose proof (f_equal (fun w : word32 => bv_unsigned w)
      (eq_trans (eq_sym Hactual_bits) Hbits)) as Hu.
    unfold zext32 in Hu. now rewrite !bv_zero_extend_unsigned in Hu by
      (change (16 <= 32)%N; lia). }
  subst actual_half.
  set (imm := rvc_imm6 half).
  set (rd := bv_extract 7 5 half).
  assert (Hfields_c : rvc_ci_fields half imm rd).
  { unfold imm, rd. apply rvc_ci_fields_intro; [exact Hq|exact Hfunct|reflexivity]. }
  assert (Hrd_c : ST.Regidx rd <> ST.Regidx rvc_x0).
  { unfold rd. intros Heq. apply Hrd. injection Heq as Hbits_eq.
    apply bv_eq. exact Hbits_eq. }
  pose proof (scalar_rvc_c_addi_encoding half imm rd Hfields_c Hrd_c) as Hencoding.
  destruct Hencoding as [_ Hdecode _ _].
  inversion Hfetch; subst.
  (* The fetch constructor fixes the generated body through its decode result. *)
  assert (Hlo : lo = half).
  { apply bv_eq.
    change (bv_unsigned (zext32 lo) = bv_unsigned (zext32 half)) in H0.
    unfold zext32 in H0.
    now rewrite !bv_zero_extend_unsigned in H0 by (change (16 <= 32)%N; lia). }
  subst lo. rewrite Hdecode in H1. injection H1 as Hvm.
  destruct body as [base | upper]; [|cbn [vm_rvc_body] in Hvm; discriminate].
  destruct base; cbn [vm_rvc_body vm_base_alu] in Hvm; try discriminate.
  all: try destruct op; cbn in Hvm; try discriminate.
  all: inversion Hvm; subst; clear Hvm.
  assert (Himm0 : imm0 = @Sail.sign_extend' 6 12 imm).
  { assert (Heq64 : sext64 (@Sail.sign_extend' 6 12 imm) = sext64 imm0).
    { apply bv_eq. exact H5. }
    symmetry. eapply observed_caddi_sext64_injective. exact Heq64. }
  subst imm0.
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ (proj2 (proj2 Hinv))) as Hempty.
  assert (Hbody_buffer : hart_sbuf (retire_rvc_body h
    (RvcBaseALU (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd)) rd tlb ic) = []).
  { unfold retire_rvc_body, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0));
      cbn [set_csr set_pc bump_counters set_icache set_tlb];
      unfold set_icache, set_tlb; cbn; rewrite Hempty; cbn; reflexivity. }
  assert (Hsame_buffer : set_sbuf (retire_rvc_body h
    (RvcBaseALU (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd)) rd tlb ic) [] =
    retire_rvc_body h (RvcBaseALU (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd)) rd tlb ic).
  { destruct (retire_rvc_body h
    (RvcBaseALU (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd)) rd tlb ic);
      cbn in Hbody_buffer |- *;
      now rewrite Hbody_buffer. }
  rewrite Hsame_buffer in Hmacro, Hfinal.
  assert (Hfetchbus : bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys)).
  { inversion Hclock; subst; cbn in *.
    eapply bus_txns_step_append; eassumption. }
  assert (Hcoherent : icache_byte_matches_ram (sys_ram sys) (hart_icache h)).
  { exact (proj1 (proj2 Hinv)). }
  assert (Haperture : Forall (fun txn =>
    req_in_range 0x80000000 0x80000000 (fst txn) = true) event_txns).
  { eapply scalar_exact_board_retired_bus_low_bound_is_ram; eassumption. }
  eapply scalar_exact_board_generated_c_addi_served_round_of_match
    with (event_txns := event_txns) (source_boundary := source_boundary);
    try eassumption; try reflexivity.
  all: try exact Hfetchbus; try exact Hcoherent.
Qed.

End ObservedCAddiServedLowBound.
