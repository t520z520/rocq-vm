(** * Observed replay for one concrete raw RORI encoding. *)
From Stdlib Require Import List.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps IntArith.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus IrqEquivTimerProfile MacroSchedule
  SailMacroOutcome
  BExtEquiv_Zbb
  ScalarAccessBoardBitmanip ScalarAccessBoardExactPmaZbbZbs
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaObservedBitmanip
  ScalarAccessBoardExactPmaRoriGeneratedDecoder.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition rori5_board := sail_rva20s64_board_config 0x80000000.
Local Definition rori5_handle := sail_scalar_physical_effects rori5_board.
Local Definition rori5_raw := Z_to_bv 32 0x6052d293.
Local Definition rori5_rs1 := Z_to_bv 5 5.
Local Definition rori5_rd := Z_to_bv 5 5.
Local Definition rori5_shamt := Z_to_bv 6 5.
Local Definition rori5_source_instruction :=
  I_BitmanipImm BmROR rori5_rd rori5_rs1 (zext64 rori5_shamt).
Local Definition rori5_sail_instruction :=
  BExtEquiv_Zbs.ST.RORI
    (rori5_shamt, BExtEquiv_Zbs.ST.Regidx rori5_rs1,
      BExtEquiv_Zbs.ST.Regidx rori5_rd).
Local Definition rori5_eval (h : HartState) :=
  eval_bitmanip_bin BmROR (read_xreg h rori5_rs1) (zext64 rori5_shamt).
Local Definition rori5obs_decode_handler : effect_handler_on unit :=
  fun A oc _ =>
    match oc with
    | SI.RegRead (ST.R_bitvector_64 ST.misa) _ => Some (rva20s64_misa, tt)
    | _ => None
    end.
Local Definition rori5obs_decode_run :=
  run_sail 1024 rori5obs_decode_handler
    (Sail.ext_decode rori5_raw) tt.
Local Definition rori5obs_decode_trace :
  list (SI.iEvent (fun _ => ST.exception)) := [].

Lemma rori5obs_generated_decode_run_sail :
  sail_run rori5obs_decode_handler (Sail.ext_decode rori5_raw)
    tt rori5_sail_instruction tt rori5obs_decode_trace.
Proof.
  assert (Hrun : rori5obs_decode_run =
    inl (rori5_sail_instruction, tt, rori5obs_decode_trace)).
  { unfold rori5obs_decode_run, rori5obs_decode_trace,
      rori5_raw, rori5_sail_instruction.
    vm_compute.
    repeat first [solve [reflexivity | apply bv_eq; reflexivity] | progress f_equal]. }
  exact (run_sail_sound _ _ _ _ _ _ _ Hrun).
Qed.

Definition scalar_exact_board_observed_rori5_input i s mem : Prop :=
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup sail_r_misa s = rva20s64_misa /\
  forall waiting final final_mem trace,
    sail_macro_step rori5_handle (input_step_no i) (input_exit_wait i)
      (input_tick i) s mem waiting final final_mem trace ->
    exists info,
      sail_macro_observation rori5_handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = rori5_raw.

Lemma scalar_exact_board_observed_rori5_implies_bitmanip_input i s mem :
  scalar_exact_board_observed_rori5_input i s mem ->
  scalar_exact_board_observed_bitmanip_input i s mem.
Proof.
  intros (Hexit & Htick & Hmisa & Hobserve).
  split; [exact Hexit|]. split; [exact Htick|].
  intros waiting final final_mem trace Hrun.
  destruct (Hobserve waiting final final_mem trace Hrun)
    as (info & Hobserved & Hcompressed & Hbits).
  exists info, rori5_raw, rori5_rs1, rori5_rd, rori5_source_instruction,
    rori5_sail_instruction, rori5_eval.
  split; [exact Hobserved|]. split; [exact Hcompressed|].
  split; [exact Hbits|]. split.
  - vm_compute. repeat first [solve [reflexivity | apply bv_eq; reflexivity] | progress f_equal].
  - split.
    + change (R_scalar_bitmanip rori5_rs1 rori5_rd
        (I_BitmanipImm BmROR rori5_rd rori5_rs1 (zext64 rori5_shamt))
        (BExtEquiv_Zbs.ST.RORI
          (rori5_shamt, BExtEquiv_Zbs.ST.Regidx rori5_rs1,
            BExtEquiv_Zbs.ST.Regidx rori5_rd))
        (fun h => eval_bitmanip_bin BmROR (read_xreg h rori5_rs1)
          (zext64 rori5_shamt))).
      apply (@ScalarRotateImmediate rori5_rs1 rori5_rd rori5_shamt).
    + intros fetched Hfetched.
      assert (Hmisa_fetched : ST.register_lookup sail_r_misa fetched = rva20s64_misa)
        by (rewrite Hfetched; exact Hmisa).
      exists rori5obs_decode_trace.
      eapply (sail_run_embed rori5obs_decode_handler
        (with_registers reject_effects) (fun _ => fetched)).
      * intros U oc st v st' Hagree.
        destruct oc; cbn [rori5obs_decode_handler] in Hagree; try discriminate.
        destruct reg; cbn [rori5obs_decode_handler] in Hagree; try discriminate.
        destruct r; cbn [rori5obs_decode_handler] in Hagree; try discriminate.
        inversion Hagree; subst. cbn [with_registers reject_effects].
        change (SailBridge.ST.register_lookup
          (SailBridge.ST.R_bitvector_64 SailBridge.ST.misa) fetched =
            rva20s64_misa) in Hmisa_fetched.
        now rewrite Hmisa_fetched.
      * exact rori5obs_generated_decode_run_sail.
Qed.

Theorem scalar_exact_board_observed_rori5_outcome_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_rori5_input.
Proof.
  intros i sys h s waiting s1 mem1 trace Hboundary Hpmm Hadmit Hrun.
  eapply (scalar_exact_board_observed_bitmanip_outcome_matcher
    initial_ram disk sectors i sys h s waiting s1 mem1 trace Hboundary Hpmm).
  - now apply scalar_exact_board_observed_rori5_implies_bitmanip_input.
  - exact Hrun.
Qed.
