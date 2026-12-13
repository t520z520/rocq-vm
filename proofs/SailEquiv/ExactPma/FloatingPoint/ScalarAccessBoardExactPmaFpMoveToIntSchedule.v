(** * Admit FMV.X.W and FMV.X.D from computed instruction bits and the floating-point enable state *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule HartStateEquiv MachineRegisterEquiv
  ScalarAccessFpMoveEncoding ScalarAccessFpMoveState ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaBaseAluSchedule ScalarAccessBoardExactPmaFpMoveToInt ScalarAccessBoardExactPmaObservedFpMoveToInt.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_observed_fp_move_to_int_width (raw : word32) : option FpWidth :=
  let rd := bv_extract 7 5 raw in
  let rs1 := bv_extract 15 5 raw in
  find (fun fmt => bool_decide (raw = encode_fp_move fmt false rd rs1)) [Fp32; Fp64].

Lemma scalar_observed_fp_move_to_int_width_sound raw fmt :
  scalar_observed_fp_move_to_int_width raw = Some fmt ->
  raw = encode_fp_move fmt false (bv_extract 7 5 raw) (bv_extract 15 5 raw).
Proof.
  unfold scalar_observed_fp_move_to_int_width.
  intro H. apply find_some in H as [_ H]. now apply bool_decide_eq_true in H.
Qed.

Lemma scalar_observed_fp_move_to_int_width_complete fmt rd rs1 :
  scalar_observed_fp_move_to_int_width (encode_fp_move fmt false rd rs1) = Some fmt.
Proof.
  destruct (scalar_observed_fp_move_to_int_width (encode_fp_move fmt false rd rs1)) as [found |] eqn:Hfind.
  - pose proof (scalar_observed_fp_move_to_int_width_sound _ _ Hfind) as Hencoded.
    rewrite encode_fp_move_rd, encode_fp_move_rs1 in Hencoded.
    pose proof (f_equal decode32 Hencoded) as Hdecoded.
    rewrite !vm_decode_fp_move in Hdecoded.
    change (Some (I_FMvFToX fmt rd rs1) = Some (I_FMvFToX found rd rs1)) in Hdecoded.
    now inversion Hdecoded.
  - unfold scalar_observed_fp_move_to_int_width in Hfind.
    rewrite encode_fp_move_rd, encode_fp_move_rs1 in Hfind.
    assert (Hin : In fmt [Fp32; Fp64]) by (destruct fmt; simpl; tauto).
    pose proof (@List.find_none _ _ _ Hfind fmt Hin) as Hmissing.
    apply bool_decide_eq_false in Hmissing. exfalso. exact (Hmissing eq_refl).
Qed.

Section ObservedFpMoveToInt.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_observed_fp_move_to_int_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fmt,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      scalar_observed_fp_move_to_int_width (ST.instr_info_instbits info) = Some fmt.

Theorem scalar_exact_board_observed_fp_move_to_int_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_fp_move_to_int_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ (Hexit & Htick & Hfs & Hadmit) Hrun.
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & fmt & Htyped & Hcompressed & Hwidth).
  pose proof (scalar_observed_fp_move_to_int_width_sound _ _ Hwidth) as Hbits.
  set (rd := bv_extract 7 5 (ST.instr_info_instbits info)) in *.
  set (rs1 := bv_extract 15 5 (ST.instr_info_instbits info)) in *.
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite <- Hactive in Htyped.
  destruct (scalar_exact_board_reachable_observed_fp_move_to_int_retires
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    info fmt rd rs1 Hinvariant Hfixed Hretired Htyped Hcompressed Hbits Hfs)
    as (fetch_txns & tlb & ic & _ & Hlabel & Hclock & Hnext & _ & Hmemory & Hcontrols & _ & _).
  set (h' := set_sbuf (retire_to
    (write_xreg (set_icache (set_tlb h tlb) ic) rd (scalar_fp_move_to_x_value fmt (read_freg h rs1)))
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', (mkHartMacroObservation HRetired fetch_txns).
  split; [exact Hmemory|].
  constructor; [exact Hlabel| |exact Hclock|exact Hnext|exact Hcontrols].
  now rewrite Hexit.
Qed.

End ObservedFpMoveToInt.
