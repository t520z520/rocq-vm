(** * Symbolic decode and exact-PMA replay of FCVT.L.S and FCVT.LU.S *)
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
  ScalarAccessFpCvtI2FDecode ScalarAccessFpCvtF2ILongPrefix ScalarAccessFpCvtF2IEncoding
  FloatEquiv_Cvt ScalarAccessFpCvtF2I ScalarAccessFpCvtF2I64Decode ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaFpToIntCertified.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Lemma scalar_f2i_rounding_matches rm :
  Sail.encdec_rounding_mode_backwards_matches (Sail.encdec_rounding_mode_forwards rm) = true.
Proof. destruct rm; reflexivity. Qed.

Local Definition scalar_fp_f2i_s_long_shared_tail unsigned rm rd rs1 :
  {rest : ST.M ST.instruction |
    proj1_sig (scalar_fp_f2i_s_long_checked_prefix unsigned rm rd rs1) = rest}.
Proof.
  eexists.
  abstract (
    lazymatch goal with
    | |- ?left = ?right =>
        let residual := eval lazy beta iota zeta delta
          [scalar_fp_f2i_s_long_checked_prefix proj1_sig] in left in
        change (residual = right)
    end;
    repeat (scalar_f2i_long_peel_false); reflexivity).
Defined.

Local Ltac scalar_fp_f2i_s_long_select_arm ifmt rm rd rs1 :=
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta
        [scalar_fp_f2i_s_long_shared_tail scalar_fp_f2i_long_int_fmt proj1_sig] in left in
      change (residual = right)
  end;
  repeat (scalar_f2i_long_peel_false);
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
      assert (Hbranch : candidate = scalar_fp_f2i_s64_candidate ifmt rm rd rs1)
        by reflexivity;
      rewrite Hbranch;
      reflexivity
  end.

Local Definition scalar_fp_f2i_s_long_selected_branch unsigned rm rd rs1 :
  {rest : ST.M ST.instruction |
    proj1_sig (scalar_fp_f2i_s_long_shared_tail unsigned rm rd rs1) = rest}.
Proof.
  destruct unsigned.
  - eexists. abstract (scalar_fp_f2i_s_long_select_arm FmtU64 rm rd rs1).
  - eexists. abstract (scalar_fp_f2i_s_long_select_arm FmtI64 rm rd rs1).
Defined.

Definition scalar_fp_f2i_long_decodes_from_guard fmt : Prop :=
  forall fallback s unsigned rm rd rs1 guard_trace,
    sail_run (with_registers fallback) (scalar_fp_sign_guard fmt) s true s guard_trace ->
    exists decode_trace,
      sail_run (with_registers fallback)
        (Sail.ext_decode (encode_fp_f2i fmt (scalar_fp_f2i_long_int_fmt unsigned) rm rd rs1)) s
        (scalar_fp_f2i_sail_instr_for fmt (scalar_fp_f2i_long_int_fmt unsigned) rd rs1 rm) s decode_trace.

Local Ltac scalar_fp_f2i_s_long_finish Hcandidate :=
  lazymatch goal with
  | |- exists tr, sail_run ?handler ?program ?before ?result ?after tr =>
      let selected := eval lazy beta iota zeta delta
        [scalar_fp_f2i_s_long_selected_branch proj1_sig] in program in
      change (exists tr, sail_run handler selected before result after tr)
  end;
  eexists; eapply sail_run_bind; [exact Hcandidate|constructor].

Theorem sail_decode_fp_f2i_s_long_from_guard :
  scalar_fp_f2i_long_decodes_from_guard Fp32.
Proof.
  intros fallback s unsigned rm rd rs1 guard_trace Hguard.
  change (sail_run (with_registers fallback) (Sail.haveSingleFPU tt) s true s guard_trace)
    in Hguard.
  destruct (scalar_fp_f2i_s_64_guard_run fallback s guard_trace Hguard) as (tg & Hlong).
  destruct unsigned.
  - destruct (scalar_fp_f2i_s64_candidate_runs fallback s FmtU64 rm rd rs1 tg Hlong)
      as (tc & Hcandidate).
    rewrite (proj2_sig (scalar_fp_f2i_s_long_checked_prefix true rm rd rs1)),
      (proj2_sig (scalar_fp_f2i_s_long_shared_tail true rm rd rs1)),
      (proj2_sig (scalar_fp_f2i_s_long_selected_branch true rm rd rs1)).
    scalar_fp_f2i_s_long_finish Hcandidate.
  - destruct (scalar_fp_f2i_s64_candidate_runs fallback s FmtI64 rm rd rs1 tg Hlong)
      as (tc & Hcandidate).
    rewrite (proj2_sig (scalar_fp_f2i_s_long_checked_prefix false rm rd rs1)),
      (proj2_sig (scalar_fp_f2i_s_long_shared_tail false rm rd rs1)),
      (proj2_sig (scalar_fp_f2i_s_long_selected_branch false rm rd rs1)).
    scalar_fp_f2i_s_long_finish Hcandidate.
Qed.

Section Replay.
Context `{fops : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_fp_to_int_long_admissible fmt i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  negb (bool_decide (bv_unsigned
    (bv_extract 13 2 (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists unsigned rm_in rm rd rs1 fetched trace,
    resolve_rm (Sail.encdec_rounding_mode_forwards rm_in)
      (ST.register_lookup (ST.R_bitvector_32 ST.fcsr) s) = Some rm /\
    (forall sys h, related sys h s -> mem = board_memory sys ->
      scalar_exact_fp_to_int_certified_compatible h fmt (scalar_fp_f2i_long_int_fmt unsigned) rm_in rd rs1) /\
    sail_run handle (Sail.fetch tt)
      (sampled, mem) (ST.F_Base (encode_fp_f2i fmt (scalar_fp_f2i_long_int_fmt unsigned) rm_in rd rs1)) (fetched, mem) trace).

Theorem scalar_exact_board_fp_to_int_long_round fmt
    (decode : scalar_fp_f2i_long_decodes_from_guard fmt) i sys h s :
  related sys h s ->
  scalar_exact_board_fp_to_int_long_admissible fmt i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (Hwait & Hticks & Hactive & Hfs & Hdispatch & unsigned & rm_in & rm & rd & rs1
      & fetched & t_fetch & Hrm & Hcompatible & Hactual).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hfs_source : fp_enabled (hart_csr h) = true).
  { rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
    exact Hfs. }
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s (encode_fp_f2i fmt (scalar_fp_f2i_long_int_fmt unsigned) rm_in rd rs1)
    fetched t_fetch Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (txns & tlb & ic & Hmatch & _ & _).
  destruct Hmatch as (_ & _ & _ & _ & Hfetched & _ & Hframe).
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s (input_step_no i) false Hboundary)
    as (_ & _ & _ & _ & _ & _ & _ & Hsample_misa).
  assert (HF :
    @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg fetched)) ('b"1") = true).
  { change (@eq_vec 1 (Sail._get_Misa_F (ST.register_lookup sail_r_misa fetched)) ('b"1") = true).
    rewrite Hframe by discriminate. rewrite Hsample_misa. reflexivity. }
  assert (HD :
    @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg fetched)) ('b"1") = true).
  { change (@eq_vec 1 (Sail._get_Misa_D (ST.register_lookup sail_r_misa fetched)) ('b"1") = true).
    rewrite Hframe by discriminate. rewrite Hsample_misa. reflexivity. }
  destruct (scalar_fp_sign_guard_runs reject_effects (set_tlb h tlb) fetched fmt
    Hfetched Hfs_source HF (fun _ => HD)) as (tg & Hguard).
  pose proof (decode reject_effects fetched unsigned rm_in rd rs1 tg Hguard) as Hdecoded.
  apply (scalar_exact_board_fp_to_int_certified_round initial_ram disk sectors i sys h s Hrelated).
  split; [exact Hwait|]. split; [exact Hticks|]. split; [exact Hactive|].
  split; [exact Hfs|]. split; [exact Hdispatch|].
  exists fmt, (scalar_fp_f2i_long_int_fmt unsigned), rm_in, rm, rd, rs1, fetched, t_fetch.
  split; [exact Hrm|]. split; [exact Hcompatible|].
  split; [exact Hdecoded|exact Hactual].
Qed.

Definition scalar_exact_board_fp_to_int_single_long_admissible :=
  scalar_exact_board_fp_to_int_long_admissible Fp32.

Theorem scalar_exact_board_fp_to_int_single_long_round i sys h s :
  related sys h s ->
  scalar_exact_board_fp_to_int_single_long_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  exact (scalar_exact_board_fp_to_int_long_round Fp32 sail_decode_fp_f2i_s_long_from_guard
    i sys h s).
Qed.

End Replay.
