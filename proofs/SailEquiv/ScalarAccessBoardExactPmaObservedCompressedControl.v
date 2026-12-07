(** * Recover a compressed control retirement and its exact redirect *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 IntArith FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  HartStateEquiv PCBridge XRegBridge ExecEquiv_Jump ExecEquiv_Branch ICacheBoundary
  ScalarAccessRvcControlDecode ScalarAccessRvcIndirectJumpDecode ScalarAccessBoardDispatchRvcControlCoverage
  ScalarAccessSourceBoardMacro ScalarAccessBoardControls ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredFetchWitness
  ScalarAccessBoardExactPmaRvcControl ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Inductive scalar_observed_compressed_control_effect (h : HartState) (half : word16) :
    reg_id -> option word64 -> Prop :=
| ScalarObservedCompressedJump :
    bv_extract 0 2 half = Z_to_bv 2 1 ->
    bv_extract 13 3 half = Z_to_bv 3 5 ->
    scalar_observed_compressed_control_effect h half rvc_x0
      (Some (bv_add (hart_pc h) (sext64 (@Sail.sign_extend' 12 21 (rvc_jump_delta half)))))
| ScalarObservedCompressedZeroBranch (neq : bool) :
    bv_extract 0 2 half = Z_to_bv 2 1 ->
    bv_extract 13 3 half = Z_to_bv 3 (if neq then 7 else 6) ->
    scalar_observed_compressed_control_effect h half rvc_x0
      (if eval_branch (vm_bop (if neq then ST.BNE else ST.BEQ))
        (read_xreg h (rvc_reg (bv_extract 7 3 half))) (read_xreg h rvc_x0)
       then Some (bv_add (hart_pc h) (sext64 (@Sail.sign_extend' 9 13 (rvc_branch_delta half))))
       else None)
| ScalarObservedCompressedIndirectJump (link : bool) :
    bv_extract 12 4 half = Z_to_bv 4 (if link then 9 else 8) ->
    bv_extract 0 7 half = Z_to_bv 7 2 ->
    bv_unsigned (bv_extract 7 5 half) <> 0 ->
    scalar_observed_compressed_control_effect h half (rvc_indirect_jump_rd link)
      (Some (sail_jalr_target (read_xreg h (bv_extract 7 5 half)) (Z_to_bv 12 0))).

Local Definition compressed_control_hart h tlb ic rd redirect :=
  let next := match redirect with Some pc => pc | None => bv_add_Z (hart_pc h) 2 end in
  set_sbuf (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd
    (bv_add_Z (hart_pc h) 2)) next) [].

Local Lemma scalar_observed_compressed_half (half : word16) :
  bv_extract 0 16 (bv_zero_extend 32 half) = half.
Proof.
  apply bv_eq. rewrite bv_extract_0_unsigned, bv_zero_extend_unsigned by (change (16 <= 32)%N; lia).
  apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Theorem scalar_exact_board_reachable_observed_compressed_control_round `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = true ->
  scalar_compressed_control_encoding (bv_extract 0 16 (ST.instr_info_instbits info)) ->
  waiting = false /\
  exists half fetch_txns tlb ic rd redirect,
    let h' := compressed_control_hart h tlb ic rd redirect in
    let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
    ST.instr_info_instbits info = bv_zero_extend 32 half /\
    scalar_observed_compressed_control_effect h half rd redirect /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired fetch_txns) h' (sys_ram sys) /\
    sail_pc final = match redirect with Some pc => pc | None => bv_add_Z (hart_pc h) 2 end /\
    sail_xread final rd = (if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
      else bv_add_Z (hart_pc h) 2) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys' /\ scalar_board_controls_preserved s final.
Proof.
  intros initial Hinvariant Hactual Hretired Htyped Hcompressed Hraw.
  pose proof Hinvariant as (Hreach & Hcoherent & Hrelated).
  destruct (scalar_exact_board_reachable_observed_retirement_fetch_bits initial_ram disk sectors
    sys h s step_no waiting final final_mem trace Hinvariant Hactual Hretired)
    as (Hwait & found & fetch_txns & tlb & ic & fetched & t_fetch & Hobserved & Htrace & Hkind).
  pose proof (sail_macro_observation_unique handle step_no false (fun _ => true)
    _ s (board_memory sys) waiting final final_mem trace waiting final final_mem trace
    Hactual Hactual _ _ Hobserved Htyped) as Hsame.
  pose proof (f_equal smo_raw_step Hsame) as Hstep.
  change (ST.Step_Execute (ST.Retire_Success tt, found) =
    ST.Step_Execute (ST.Retire_Success tt, info)) in Hstep.
  assert (Hinfo : found = info) by congruence. subst found.
  destruct Hkind as [(raw & Hbase & _ & _) | (half & _ & Hbits & Hmatch)]; [congruence|].
  rewrite Hbits, scalar_observed_compressed_half in Hraw.
  pose proof Hmatch as (Hsource_fetch & Hbus & _).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final final_mem trace
    Hrelated Hwait Hactual Hretired) as Hnone.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) fetch_txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys) ltac:(lia)
    Hcoherent Hsource_fetch Hbus) as [Hicache _].
  assert (Hpaired : exists rd redirect expected expected_trace,
    let h' := compressed_control_hart h tlb ic rd redirect in
    let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
    scalar_observed_compressed_control_effect h half rd redirect /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired fetch_txns) h' (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
      false expected (board_memory sys') expected_trace /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' expected /\
    R_scalar_exact_board_boundary 0x80000000 sys' h' expected /\
    scalar_board_controls_preserved s expected).
  { destruct Hraw as [(Hq & [Hjump | Hbranch]) | (Hlow & Hrs & Htop)].
    - destruct (scalar_exact_board_c_j_from_matched_fetch_with_controls
        sys h s step_no fetch_txns half tlb ic fetched t_fetch Hrelated Hwait Hnone Hq Hjump Hmatch Htrace)
        as (expected & expected_trace & Hsource & Hrun & _ & Hclock & Hnext & Hcontrols).
      do 4 eexists. split; [exact (ScalarObservedCompressedJump h half Hq Hjump)|].
      exact (conj Hsource (conj Hrun (conj Hclock (conj Hnext Hcontrols)))).
    - assert (Hneq : exists neq : bool, bv_extract 13 3 half = Z_to_bv 3 (if neq then 7 else 6)).
      { destruct Hbranch as [Hbeq | Hbne]; [exists false | exists true]; assumption. }
      destruct Hneq as (neq & Hfunct3).
      destruct (scalar_exact_board_c_zero_branch_from_matched_fetch_with_controls
        sys h s step_no fetch_txns half tlb ic fetched t_fetch neq Hrelated Hwait Hnone Hq Hfunct3 Hmatch Htrace)
        as (expected & expected_trace & Hsource & Hrun & _ & Hclock & Hnext & Hcontrols).
      do 4 eexists. split; [exact (ScalarObservedCompressedZeroBranch h half neq Hq Hfunct3)|].
      exact (conj Hsource (conj Hrun (conj Hclock (conj Hnext Hcontrols)))).
    - assert (Hlink : exists link : bool, bv_extract 12 4 half = Z_to_bv 4 (if link then 9 else 8)).
      { destruct Htop as [Hjr | Hjalr]; [exists false | exists true]; assumption. }
      destruct Hlink as (link & Htop_link).
      destruct (scalar_exact_board_rvc_indirect_jump_from_matched_fetch_with_controls
        sys h s step_no fetch_txns half tlb ic fetched t_fetch link Hrelated Hwait Hnone Htop_link Hlow Hrs Hmatch Htrace)
        as (expected & expected_trace & Hsource & Hrun & _ & Hclock & Hnext & Hcontrols).
      do 4 eexists. split; [exact (ScalarObservedCompressedIndirectJump h half link Htop_link Hlow Hrs)|].
      exact (conj Hsource (conj Hrun (conj Hclock (conj Hnext Hcontrols)))). }
  destruct Hpaired as (rd & redirect & expected & expected_trace & Heffect &
    Hsource & Hrun & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (Hwaiting & Hend & Hmem & _).
  subst expected.
  set (h' := compressed_control_hart h tlb ic rd redirect).
  assert (Hpc : hart_pc h' =
    match redirect with Some pc => pc | None => bv_add_Z (hart_pc h) 2 end) by reflexivity.
  assert (Hlink : read_xreg h' rd =
      (if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0 else bv_add_Z (hart_pc h) 2)).
  { unfold read_xreg, h', compressed_control_hart, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); [reflexivity|].
    change ((if bool_decide (rd = rd) then bv_add_Z (hart_pc h) 2 else hart_xregs h rd) =
      bv_add_Z (hart_pc h) 2).
    now rewrite bool_decide_eq_true_2 by reflexivity. }
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hnext) as Hfinal_hart.
  assert (Hfinal_cache : icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
  { unfold h', compressed_control_hart, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache. }
  split; [exact Hwaiting|].
  exists half, fetch_txns, tlb, ic, rd, redirect.
  split; [exact Hbits|]. split; [exact Heffect|]. split; [exact Hsource|].
  split.
  { rewrite <- Hpc. symmetry. exact (R_hart_pc _ _ Hfinal_hart). }
  split.
  { rewrite <- Hlink. symmetry. exact (R_hart_xregs _ _ Hfinal_hart rd). }
  split; [exact Hclock|]. split; [|exact (conj Hmem Hcontrols)].
  split.
  - destruct Hclock as [[Hschedule _ _] _].
    eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  - exact (conj Hfinal_cache Hnext).
Qed.

Definition scalar_exact_board_observed_compressed_control_input i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = true /\
      scalar_compressed_control_encoding (bv_extract 0 16 (ST.instr_info_instbits info)).

Theorem scalar_exact_board_observed_compressed_control_ram_outcome_matcher `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_compressed_control_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & Htyped & Hcompressed & Hword).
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
  destruct (scalar_exact_board_reachable_observed_compressed_control_round initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info Hinvariant Hrun Hretired
    ltac:(now rewrite Hactive) Hcompressed Hword)
    as (_ & half & txns & tlb & ic & rd & redirect & _ & _ & Hsource & _ & _ & Hclock & Hnext & Hmem & Hcontrols).
  eexists _, _, (mkHartMacroObservation HRetired txns).
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired). now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.
