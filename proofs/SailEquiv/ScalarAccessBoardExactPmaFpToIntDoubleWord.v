(** * Symbolic decode and exact-PMA replay of FCVT.W.D and FCVT.WU.D *)
From Stdlib Require Import Bool List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailWordOps
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull FenceEquiv MacroSchedule Bitfield
  ScalarAccessFpSignDecode ScalarAccessFpSignEncoding MulEquiv_DecodeFull
  ScalarAccessFpCvtI2FDecode ScalarAccessFpCvtF2IWordPrefix ScalarAccessFpCvtF2IDoubleWordPrefix
  ScalarAccessFpCvtF2IDoubleWordTail ScalarAccessFpCvtF2IEncoding ScalarAccessFpCvtF2I64Decode ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaFpToIntWord SailRunBindInversion.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Lemma scalar_f2i_rounding_matches rm :
  Sail.encdec_rounding_mode_backwards_matches (Sail.encdec_rounding_mode_forwards rm) = true.
Proof. destruct rm; reflexivity. Qed.

Local Definition scalar_fp_f2i_d_word_shared_tail unsigned rm rd rs1 :
  {rest : ST.M ST.instruction |
    proj1_sig (scalar_fp_f2i_d_word_checked_tail unsigned rm rd rs1) = rest}.
Proof.
  eexists.
  abstract (
    lazymatch goal with
    | |- ?left = ?right =>
        let residual := eval lazy beta iota zeta delta
          [scalar_fp_f2i_d_word_checked_tail scalar_fp_f2i_d_word_checked_prefix proj1_sig] in left in
        change (residual = right)
    end;
    repeat (scalar_f2i_word_peel_false); reflexivity).
Defined.

Local Ltac scalar_fp_f2i_d_word_select_arm ifmt rm rd rs1 :=
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta
        [scalar_fp_f2i_d_word_shared_tail scalar_fp_f2i_word_int_fmt proj1_sig] in left in
      change (residual = right)
  end;
  repeat (scalar_f2i_word_peel_false);
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?candidate else ?other) ?next = _ =>
      let H := fresh "Hmatch" in
      assert (H : test = true) by
        (cbn [Sail.encdec_freg_backwards_matches];
         rewrite MulEquiv_DecodeFull.reg_decoding_matches,
           sail_slice_imm12, encode_fp_f2i_imm12, sail_slice_funct3, encode_fp_f2i_rm,
           scalar_f2i_rounding_matches, (sail_low7 32), encode_fp_f2i_opcode;
         reflexivity);
      refine (eq_trans (scalar_i2f_select_candidate test candidate other next H) _);
      let Hbranch := fresh "Hbranch" in
      assert (Hbranch : candidate = scalar_fp_f2i_d32_candidate ifmt rm rd rs1) by
        (unfold scalar_fp_f2i_d32_candidate, scalar_fp_f2i_d_32_guard;
         rewrite scalar_fp_f2i_64_rs1_decodes;
         reflexivity);
      rewrite Hbranch;
      reflexivity
  end.

Local Definition scalar_fp_f2i_d_word_selected_branch unsigned rm rd rs1 :
  {rest : ST.M ST.instruction |
    proj1_sig (scalar_fp_f2i_d_word_shared_tail unsigned rm rd rs1) = rest}.
Proof.
  destruct unsigned.
  - eexists. abstract (scalar_fp_f2i_d_word_select_arm FmtU32 rm rd rs1).
  - eexists. abstract (scalar_fp_f2i_d_word_select_arm FmtI32 rm rd rs1).
Defined.

Local Ltac scalar_fp_f2i_d_word_finish Hcandidate :=
  lazymatch goal with
  | |- exists tr, sail_run ?handler ?program ?before ?result ?after tr =>
      let selected := eval lazy beta iota zeta delta
        [scalar_fp_f2i_d_word_selected_branch proj1_sig] in program in
      change (exists tr, sail_run handler selected before result after tr)
  end;
  eexists; eapply sail_run_bind; [exact Hcandidate|constructor].

Theorem sail_decode_fp_f2i_d_word_from_guard :
  scalar_fp_f2i_word_decodes_from_guard Fp64.
Proof.
  intros fallback s unsigned rm rd rs1 guard_trace Hguard.
  unfold scalar_fp_sign_guard, ST.Defs.and_boolM in Hguard.
  destruct (sail_run_bind_decompose _ _ _ _ _ _ _ Hguard)
    as (enabled & middle & prefix & tail & Hdouble & Htail & _).
  destruct enabled; cbn beta iota in Htail; inversion Htail; subst.
  destruct (scalar_fp_f2i_d_32_guard_run fallback s rs1 prefix Hdouble) as (tg & Hlong).
  destruct unsigned.
  - destruct (scalar_fp_f2i_d32_candidate_runs fallback s FmtU32 rm rd rs1 tg Hlong)
      as (tc & Hcandidate).
    rewrite (proj2_sig (scalar_fp_f2i_d_word_checked_prefix true rm rd rs1)),
      (proj2_sig (scalar_fp_f2i_d_word_checked_tail true rm rd rs1)),
      (proj2_sig (scalar_fp_f2i_d_word_shared_tail true rm rd rs1)),
      (proj2_sig (scalar_fp_f2i_d_word_selected_branch true rm rd rs1)).
    scalar_fp_f2i_d_word_finish Hcandidate.
  - destruct (scalar_fp_f2i_d32_candidate_runs fallback s FmtI32 rm rd rs1 tg Hlong)
      as (tc & Hcandidate).
    rewrite (proj2_sig (scalar_fp_f2i_d_word_checked_prefix false rm rd rs1)),
      (proj2_sig (scalar_fp_f2i_d_word_checked_tail false rm rd rs1)),
      (proj2_sig (scalar_fp_f2i_d_word_shared_tail false rm rd rs1)),
      (proj2_sig (scalar_fp_f2i_d_word_selected_branch false rm rd rs1)).
    scalar_fp_f2i_d_word_finish Hcandidate.
Qed.

Section Replay.
Context `{fops : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_fp_to_int_double_word_admissible :=
  scalar_exact_board_fp_to_int_word_admissible initial_ram disk sectors Fp64.

Theorem scalar_exact_board_fp_to_int_double_word_round i sys h s :
  related sys h s ->
  scalar_exact_board_fp_to_int_double_word_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  exact (scalar_exact_board_fp_to_int_word_round initial_ram disk sectors Fp64 sail_decode_fp_f2i_d_word_from_guard
    i sys h s).
Qed.

End Replay.
