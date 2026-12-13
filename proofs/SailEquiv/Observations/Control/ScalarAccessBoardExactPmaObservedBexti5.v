(** * Observed replay for one concrete raw BEXTI encoding. *)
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
  BExtEquiv_Zbb BExtEquiv_Zbs
  ScalarAccessBoardBitmanip ScalarAccessBoardExactPmaZbbZbs
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaObservedBitmanip
  .
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition bexti5_board := sail_rva20s64_board_config 0x80000000.
Local Definition bexti5_handle := sail_scalar_physical_effects bexti5_board.
Local Definition bexti5_raw := Z_to_bv 32 0x4852d293.
Local Definition bexti5_rs1 := Z_to_bv 5 5.
Local Definition bexti5_rd := Z_to_bv 5 5.
Local Definition bexti5_shamt := Z_to_bv 6 5.
Local Definition bexti5_source_instruction :=
  I_BitmanipImm BmBEXT bexti5_rd bexti5_rs1 (zext64 bexti5_shamt).
Local Definition bexti5_sail_instruction :=
  BExtEquiv_Zbs.ST.ZBS_IOP
    (bexti5_shamt, BExtEquiv_Zbs.ST.Regidx bexti5_rs1,
      BExtEquiv_Zbs.ST.Regidx bexti5_rd, BExtEquiv_Zbs.ST.BEXTI).
Local Definition bexti5_eval (h : HartState) :=
  eval_bitmanip_bin BmBEXT (read_xreg h bexti5_rs1) (zext64 bexti5_shamt).
Local Definition bexti5obs_decode_handler : effect_handler_on unit :=
  fun A oc _ =>
    match oc with
    | SI.RegRead (ST.R_bitvector_64 ST.misa) _ => Some (rva20s64_misa, tt)
    | _ => None
    end.
Local Definition bexti5obs_decode_run :=
  run_sail 1024 bexti5obs_decode_handler
    (Sail.ext_decode bexti5_raw) tt.
Local Definition bexti5obs_decode_trace :
  list (SI.iEvent (fun _ => ST.exception)) := [].

Lemma bexti5obs_generated_decode_run_sail :
  sail_run bexti5obs_decode_handler (Sail.ext_decode bexti5_raw)
    tt bexti5_sail_instruction tt bexti5obs_decode_trace.
Proof.
  assert (Hrun : bexti5obs_decode_run =
    inl (bexti5_sail_instruction, tt, bexti5obs_decode_trace)).
  { unfold bexti5obs_decode_run, bexti5obs_decode_trace,
      bexti5_raw, bexti5_sail_instruction.
    vm_compute.
    repeat first [solve [reflexivity | apply bv_eq; reflexivity] | progress f_equal]. }
  exact (run_sail_sound _ _ _ _ _ _ _ Hrun).
Qed.

Definition scalar_exact_board_observed_bexti5_input i s mem : Prop :=
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup sail_r_misa s = rva20s64_misa /\
  forall waiting final final_mem trace,
    sail_macro_step bexti5_handle (input_step_no i) (input_exit_wait i)
      (input_tick i) s mem waiting final final_mem trace ->
    exists info,
      sail_macro_observation bexti5_handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = bexti5_raw.

Lemma scalar_exact_board_observed_bexti5_implies_bitmanip_input i s mem :
  scalar_exact_board_observed_bexti5_input i s mem ->
  scalar_exact_board_observed_bitmanip_input i s mem.
Proof.
  intros (Hexit & Htick & Hmisa & Hobserve).
  split; [exact Hexit|]. split; [exact Htick|].
  intros waiting final final_mem trace Hrun.
  destruct (Hobserve waiting final final_mem trace Hrun)
    as (info & Hobserved & Hcompressed & Hbits).
  exists info, bexti5_raw, bexti5_rs1, bexti5_rd, bexti5_source_instruction,
    bexti5_sail_instruction, bexti5_eval.
  split; [exact Hobserved|]. split; [exact Hcompressed|].
  split; [exact Hbits|]. split.
  - vm_compute. repeat first [solve [reflexivity | apply bv_eq; reflexivity] | progress f_equal].
  - split.
    + change (R_scalar_bitmanip bexti5_rs1 bexti5_rd
        (I_BitmanipImm BmBEXT bexti5_rd bexti5_rs1 (zext64 bexti5_shamt))
        (BExtEquiv_Zbs.ST.ZBS_IOP
          (bexti5_shamt, BExtEquiv_Zbs.ST.Regidx bexti5_rs1,
            BExtEquiv_Zbs.ST.Regidx bexti5_rd, BExtEquiv_Zbs.ST.BEXTI))
        (fun h => eval_bitmanip_bin BmBEXT (read_xreg h bexti5_rs1)
          (zext64 bexti5_shamt))).
      apply ScalarZbsImmediate. right; left. split; reflexivity.
    + intros fetched Hfetched.
      assert (Hmisa_fetched : ST.register_lookup sail_r_misa fetched = rva20s64_misa)
        by (rewrite Hfetched; exact Hmisa).
      exists bexti5obs_decode_trace.
      eapply (sail_run_embed bexti5obs_decode_handler
        (with_registers reject_effects) (fun _ => fetched)).
      * intros U oc st v st' Hagree.
        destruct oc; cbn [bexti5obs_decode_handler] in Hagree; try discriminate.
        destruct reg; cbn [bexti5obs_decode_handler] in Hagree; try discriminate.
        destruct r; cbn [bexti5obs_decode_handler] in Hagree; try discriminate.
        inversion Hagree; subst. cbn [with_registers reject_effects].
        change (SailBridge.ST.register_lookup
          (SailBridge.ST.R_bitvector_64 SailBridge.ST.misa) fetched =
            rva20s64_misa) in Hmisa_fetched.
        now rewrite Hmisa_fetched.
      * exact bexti5obs_generated_decode_run_sail.
Qed.

Theorem scalar_exact_board_observed_bexti5_outcome_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_bexti5_input.
Proof.
  intros i sys h s waiting s1 mem1 trace Hboundary Hpmm Hadmit Hrun.
  eapply (scalar_exact_board_observed_bitmanip_outcome_matcher
    initial_ram disk sectors i sys h s waiting s1 mem1 trace Hboundary Hpmm).
  - now apply scalar_exact_board_observed_bexti5_implies_bitmanip_input.
  - exact Hrun.
Qed.
