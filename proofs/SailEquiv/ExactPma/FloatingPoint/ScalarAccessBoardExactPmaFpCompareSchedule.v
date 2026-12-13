(** * Admit FEQ, FLT and FLE from computed instruction bits and the floating-point enable state *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule HartStateEquiv MachineRegisterEquiv
  ScalarAccessFpCompareEncoding ScalarAccessFpCompareState ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaBaseAluSchedule ScalarAccessBoardExactPmaFpCompare ScalarAccessBoardExactPmaObservedFpCompare.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_observed_fp_compare_kinds : list (FpWidth * FpCmpOp) :=
  [(Fp32, FpEQ); (Fp32, FpLT); (Fp32, FpLE);
   (Fp64, FpEQ); (Fp64, FpLT); (Fp64, FpLE)].

Definition scalar_observed_fp_compare_kind (raw : word32) : option (FpWidth * FpCmpOp) :=
  let rd := bv_extract 7 5 raw in
  let rs1 := bv_extract 15 5 raw in
  let rs2 := bv_extract 20 5 raw in
  find (fun kind => bool_decide (raw = encode_fp_compare (fst kind) (snd kind) rd rs1 rs2))
    scalar_observed_fp_compare_kinds.

Lemma scalar_observed_fp_compare_kind_sound raw fmt op :
  scalar_observed_fp_compare_kind raw = Some (fmt, op) ->
  raw = encode_fp_compare fmt op (bv_extract 7 5 raw) (bv_extract 15 5 raw) (bv_extract 20 5 raw).
Proof.
  unfold scalar_observed_fp_compare_kind.
  intro H. apply find_some in H as [_ H]. now apply bool_decide_eq_true in H.
Qed.

Lemma scalar_observed_fp_compare_kind_complete fmt op rd rs1 rs2 :
  scalar_observed_fp_compare_kind (encode_fp_compare fmt op rd rs1 rs2) = Some (fmt, op).
Proof.
  remember (encode_fp_compare fmt op rd rs1 rs2) as raw eqn:Hraw.
  destruct (scalar_observed_fp_compare_kind raw) as [[selected_fmt selected_op] |] eqn:Hfind.
  - pose proof (scalar_observed_fp_compare_kind_sound _ _ _ Hfind) as Hencode.
    subst raw. rewrite encode_fp_compare_rd, encode_fp_compare_rs1, encode_fp_compare_rs2 in Hencode.
    pose proof (f_equal (bv_extract 25 7) Hencode) as Hfmt.
    pose proof (f_equal (bv_extract 12 3) Hencode) as Hop.
    rewrite !encode_fp_compare_funct7 in Hfmt.
    rewrite !encode_fp_compare_funct3 in Hop.
    assert (fmt = selected_fmt).
    { destruct fmt, selected_fmt; try reflexivity;
        apply (f_equal (fun v => bv_unsigned v)) in Hfmt; vm_compute in Hfmt; discriminate. }
    assert (op = selected_op).
    { destruct op, selected_op; try reflexivity;
        apply (f_equal (fun v => bv_unsigned v)) in Hop; vm_compute in Hop; discriminate. }
    now subst selected_fmt selected_op.
  - subst raw. unfold scalar_observed_fp_compare_kind in Hfind.
    rewrite encode_fp_compare_rd, encode_fp_compare_rs1, encode_fp_compare_rs2 in Hfind.
    assert (Hin : In (fmt, op) scalar_observed_fp_compare_kinds)
      by (destruct fmt, op; simpl; tauto).
    pose proof (@List.find_none _ _ _ Hfind (fmt, op) Hin) as Hmissing.
    cbv beta iota in Hmissing.
    apply bool_decide_eq_false in Hmissing. exfalso. exact (Hmissing eq_refl).
Qed.

Definition scalar_observed_fp_compare_enabled s : Prop :=
negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true.

Definition scalar_observed_fp_compare_retirement i s mem waiting trace info fmt op : Prop :=
  sail_macro_observation handle (input_step_no i) (input_exit_wait i)
    (ST.HART_ACTIVE tt) s mem waiting trace
    (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))) /\
  ST.instr_info_compressed info = false /\
  scalar_observed_fp_compare_kind (ST.instr_info_instbits info) = Some (fmt, op).

Section ObservedFpCompare.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_observed_fp_compare_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  scalar_observed_fp_compare_enabled s /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fmt op,
      scalar_observed_fp_compare_retirement i s mem waiting trace info fmt op /\
      let raw := ST.instr_info_instbits info in
      scalar_exact_fp_compare_compatible h fmt op
        (bv_extract 7 5 raw) (bv_extract 15 5 raw) (bv_extract 20 5 raw).

Theorem scalar_exact_board_observed_fp_compare_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_fp_compare_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ (Hexit & Htick & Hfs & Hadmit) Hrun.
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  unfold scalar_observed_fp_compare_enabled in Hfs.
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hrun)
    as (info & fmt & op & (Htyped & Hcompressed & Hkind) & Hcompatible).
  pose proof (scalar_observed_fp_compare_kind_sound _ _ _ Hkind) as Hbits.
  set (rd := bv_extract 7 5 (ST.instr_info_instbits info)) in *.
  set (rs1 := bv_extract 15 5 (ST.instr_info_instbits info)) in *.
  set (rs2 := bv_extract 20 5 (ST.instr_info_instbits info)) in *.
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite <- Hactive in Htyped.
  destruct (scalar_exact_board_reachable_observed_fp_compare_retires
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    info fmt op rd rs1 rs2 Hinvariant Hfixed Hretired Htyped Hcompressed Hbits Hfs Hcompatible)
    as (fetch_txns & tlb & ic & flags & value & _ & _ & _ & Hlabel & Hclock & Hnext & _ & Hmemory & Hcontrols).
  set (h' := set_sbuf (retire_to
    (scalar_fp_compare_source_body (set_icache (set_tlb h tlb) ic) rd value flags)
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', (mkHartMacroObservation HRetired fetch_txns).
  split; [exact Hmemory|].
  constructor; [exact Hlabel| |exact Hclock|exact Hnext|exact Hcontrols].
  now rewrite Hexit.
Qed.

End ObservedFpCompare.


Definition scalar_exact_board_observed_sail_fp_compare_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  scalar_observed_fp_compare_enabled s /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fmt op, scalar_observed_fp_compare_retirement i s mem waiting trace info fmt op.

Theorem scalar_exact_board_observed_sail_fp_compare_outcome_matcher initial_ram disk sectors :
  @scalar_exact_board_ram_outcome_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_sail_fp_compare_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hinput Hrun.
  apply (@scalar_exact_board_observed_fp_compare_outcome_matcher SailFloatOps initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hrun].
  destruct Hinput as (Hexit & Htick & Hfs & Hadmit).
  refine (conj Hexit (conj Htick (conj Hfs _))).
  intros witness_sys witness_h witness_waiting witness_final witness_mem witness_trace _ _ Hwitness.
  destruct (Hadmit witness_waiting witness_final witness_mem witness_trace Hwitness)
    as (info & fmt & op & Hretirement).
  exists info, fmt, op. exact (conj Hretirement eq_refl).
Qed.
