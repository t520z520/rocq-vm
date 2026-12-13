(** * Classify typed floating-register moves and sign injection from raw bits *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule HartStateEquiv MachineRegisterEquiv
  ScalarAccessFpMoveEncoding ScalarAccessFpSignEncoding ScalarAccessFpBinaryState ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaBaseAluSchedule ScalarAccessBoardExactPmaFpRegOps ScalarAccessBoardExactPmaObservedFpReg.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_observed_fp_reg_candidates (raw : word32) : list ExactFpRegOp :=
  let rs1 := bv_extract 15 5 raw in
  let rs2 := bv_extract 20 5 raw in
  [ExactFpMoveFromInt Fp32 rs1; ExactFpMoveFromInt Fp64 rs1;
   ExactFpSign Fp32 FpSGNJ rs1 rs2; ExactFpSign Fp32 FpSGNJN rs1 rs2; ExactFpSign Fp32 FpSGNJX rs1 rs2;
   ExactFpSign Fp64 FpSGNJ rs1 rs2; ExactFpSign Fp64 FpSGNJN rs1 rs2; ExactFpSign Fp64 FpSGNJX rs1 rs2].

Definition scalar_observed_fp_reg_kind (raw : word32) : option ExactFpRegOp :=
  find (fun instruction => bool_decide (raw = encode_exact_fp_reg instruction (bv_extract 7 5 raw)))
    (scalar_observed_fp_reg_candidates raw).

Lemma scalar_observed_fp_reg_kind_sound raw instruction :
  scalar_observed_fp_reg_kind raw = Some instruction ->
  raw = encode_exact_fp_reg instruction (bv_extract 7 5 raw).
Proof.
  unfold scalar_observed_fp_reg_kind.
  intro H. apply find_some in H as [_ H]. now apply bool_decide_eq_true in H.
Qed.

Local Lemma scalar_encode_fp_reg_rd instruction rd :
  bv_extract 7 5 (encode_exact_fp_reg instruction rd) = rd.
Proof. destruct instruction; [apply encode_fp_move_rd | apply encode_fp_sign_rd]. Qed.

Local Lemma scalar_encode_fp_reg_decodes instruction rd :
  decode32 (encode_exact_fp_reg instruction rd) = Some (vm_exact_fp_reg instruction rd).
Proof. destruct instruction; [apply vm_decode_fp_move | apply vm_decode_fp_sign]. Qed.

Local Lemma scalar_encode_fp_reg_is_candidate instruction rd :
  In instruction (scalar_observed_fp_reg_candidates (encode_exact_fp_reg instruction rd)).
Proof.
  destruct instruction as [fmt rs1 | fmt op rs1 rs2].
  - unfold scalar_observed_fp_reg_candidates. cbn [encode_exact_fp_reg].
    rewrite encode_fp_move_rs1. destruct fmt; cbn [In]; tauto.
  - unfold scalar_observed_fp_reg_candidates. cbn [encode_exact_fp_reg].
    rewrite encode_fp_sign_rs1, encode_fp_sign_rs2. destruct fmt, op; cbn [In]; tauto.
Qed.

Lemma scalar_observed_fp_reg_kind_complete instruction rd :
  scalar_observed_fp_reg_kind (encode_exact_fp_reg instruction rd) = Some instruction.
Proof.
  destruct (scalar_observed_fp_reg_kind (encode_exact_fp_reg instruction rd)) as [found |] eqn:Hfind.
  - pose proof (scalar_observed_fp_reg_kind_sound _ _ Hfind) as Hencoded.
    rewrite scalar_encode_fp_reg_rd in Hencoded.
    pose proof (f_equal decode32 Hencoded) as Hdecoded.
    rewrite !scalar_encode_fp_reg_decodes in Hdecoded.
    destruct instruction, found; cbn [vm_exact_fp_reg] in Hdecoded; try discriminate;
      now inversion Hdecoded.
  - unfold scalar_observed_fp_reg_kind in Hfind.
    rewrite scalar_encode_fp_reg_rd in Hfind.
    pose proof (@List.find_none _ _ _ Hfind instruction (scalar_encode_fp_reg_is_candidate instruction rd)) as Hmissing.
    apply bool_decide_eq_false in Hmissing. exfalso. exact (Hmissing eq_refl).
Qed.

Section ObservedFpReg.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_observed_fp_reg_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info instruction,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      scalar_observed_fp_reg_kind (ST.instr_info_instbits info) = Some instruction.

Theorem scalar_exact_board_observed_fp_reg_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_fp_reg_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ (Hexit & Htick & Hfs & Hadmit) Hrun.
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & instruction & Htyped & Hcompressed & Hkind).
  pose proof (scalar_observed_fp_reg_kind_sound _ _ Hkind) as Hbits.
  set (rd := bv_extract 7 5 (ST.instr_info_instbits info)) in *.
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite <- Hactive in Htyped.
  destruct (scalar_exact_board_reachable_observed_fp_reg_retires
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    info instruction rd Hinvariant Hfixed Hretired Htyped Hcompressed Hbits Hfs)
    as (fetch_txns & tlb & ic & flags & value & _ & _ & _ & Hlabel & Hclock & Hnext & _ & Hmemory & Hcontrols).
  set (h' := set_sbuf (retire_to
    (scalar_fp_binary_source_body (set_icache (set_tlb h tlb) ic) rd value flags)
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', (mkHartMacroObservation HRetired fetch_txns).
  split; [exact Hmemory|].
  constructor; [exact Hlabel| |exact Hclock|exact Hnext|exact Hcontrols].
  now rewrite Hexit.
Qed.

End ObservedFpReg.
