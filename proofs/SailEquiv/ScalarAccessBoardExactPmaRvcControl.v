(** * Exact-PMA replay of compressed jumps and conditional branches *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode IntArith FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv
  IrqEquivUpdateFull IrqEquivTimerProfile PCBridge FenceEquiv
  SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule ICacheBoundary JumpAlignment
  ExecEquiv_Jump ExecEquiv_Branch HalfwordJumpCompositionJalr
  ScalarAccessRvcControlDecode ScalarAccessRvcIndirectJumpDecode
  ScalarAccessBoardDispatchRvcControlCoverage ScalarAccessPmaRangeComposition
  ScalarAccessDirectTranslationCache ScalarAccessSourceRamTrace SailIrqUpdate
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaJump
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardInitialBare ScalarAccessBoardReachableProfile
  ScalarAccessBoardReachableFetch BoardCurrentPcAlignment
  ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require ActualResetRHart SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Definition rvc_control_hart h tlb ic rd redirect :=
  let next := match redirect with Some pc => pc | None => bv_add_Z (hart_pc h) 2 end in
  set_sbuf (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd
    (bv_add_Z (hart_pc h) 2)) next) [].

Local Lemma scalar_exact_board_compressed_misa s h sys initial :
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  ST.register_lookup sail_r_misa initial = ST.register_lookup sail_r_misa s ->
  sail_misa_c_enabled initial.
Proof.
  intros Hboundary Hmisa.
  change (Sail._get_Misa_C (ST.register_lookup sail_r_misa initial) = Z_to_bv 1 1).
  rewrite Hmisa, (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary).
  apply bv_eq. reflexivity.
Qed.

Local Lemma scalar_exact_board_rvc_control_dispatch sys sampled fetched step_no half ins
    redirected result td tf te :
  sail_misa_c_enabled fetched ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed half) fetched ins fetched tr) ->
  Sail.execute ins = ST.returnM (ST.ExecuteAs redirected) ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, board_memory sys) None (sampled, board_memory sys) td ->
  sail_run handle (Sail.fetch tt) (sampled, board_memory sys) (ST.F_RVC half)
    (fetched, board_memory sys) tf ->
  sail_run handle (Sail.execute redirected)
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2), board_memory sys)
    Sail.RETIRE_SUCCESS (result, board_memory sys) te ->
  exists info tr, sail_run handle (Sail.run_hart_active step_no)
    (sampled, board_memory sys) (ST.Step_Execute (Sail.RETIRE_SUCCESS, info))
    (result, board_memory sys) tr.
Proof.
  intros HC Hdecode Hlower Hlanding Hdispatch Hfetch Hexec.
  assert (Hreenter : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, board_memory sys) false (sampled, board_memory sys) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  exact (rvc_control_run_hart_active board (board_memory sys)
    sampled fetched step_no half ins redirected Sail.RETIRE_SUCCESS result false
    td [] tf te HC Hdecode Hlower Hdispatch Hreenter Hfetch Hlanding Hexec).
Qed.

Theorem scalar_exact_board_c_j_from_matched_fetch_with_controls `{FloatOps}
    sys h s step_no txns half tlb ic fetched fetch_trace :
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let imm21 := @Sail.sign_extend' 12 21 (rvc_jump_delta half) in
  let next := bv_add (hart_pc h) (sext64 imm21) in
  let h_final := rvc_control_hart h tlb ic rvc_x0 (Some next) in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  bv_extract 0 2 half = Z_to_bv 2 1 ->
  bv_extract 13 3 half = Z_to_bv 3 5 ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched fetch_trace ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      h (sys_ram sys) (mkHartMacroObservation HRetired txns) h_final (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true) s (board_memory sys) false
      final (board_memory sys_final) trace /\
    sail_macro_observes_hart_outcome handle step_no false s (board_memory sys)
      false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros sampled imm21 next h_final sys_final Hboundary Hwait Hnone Hq Hf Hmatch Htrace.
  destruct Hmatch as (Hsrc & Hbus & _ & Hsail & _ & Hcache & Hframe).
  set (sail_insn := ST.C_J (rvc_jump_imm11 half)).
  set (redirected := ST.JAL (imm21, ST.Regidx rvc_x0)).
  set (source_insn := I_JAL rvc_x0 (sext64 (rvc_jump_delta half))).
  set (h_read := set_icache (set_tlb h tlb) ic).
  assert (Hsource_decode : decode16 half = Some source_insn)
    by (exact (source_rvc_jump_decode half Hq Hf)).
  assert (Hlower : Sail.execute sail_insn = ST.returnM (ST.ExecuteAs redirected)).
  { unfold sail_insn, redirected, imm21.
    rewrite sail_rvc_jump_redirect, rvc_jump_delta_concat.
    change (ST.Regidx rvc_x0) with Sail.zreg. reflexivity. }
  refine (scalar_exact_board_optional_redirect_write_from_fetch_with_controls 0x80000000 sys h s step_no
    2 (zext32 half) source_insn redirected (ST.F_RVC half)
    rvc_x0 (bv_add_Z (hart_pc h) 2) (Some next) tlb ic txns Hboundary Hwait Hnone _ _ _ _ Htrace).
  - intros _ _ _ _. rewrite Hsource_decode in Hsrc.
    split; [exact Hsrc|]. split; [exact Hbus|].
    exists fetched, fetch_trace. exact (conj Hsail (conj Hcache Hframe)).
  - intros ss body_in result td tf te _ Hmisa_fetched Hlanding Hdispatch Hfetch Hexec.
    pose proof (scalar_exact_board_compressed_misa s h sys body_in Hboundary Hmisa_fetched) as HC.
    refine (scalar_exact_board_rvc_control_dispatch sys ss body_in step_no half sail_insn
      redirected result td tf te HC _ Hlower Hlanding Hdispatch Hfetch Hexec).
    exact (sail_decode_c_j_runs reject_effects body_in half HC Hq Hf).
  - intros initial Hinitial Hfall Hinitial_misa Heven.
    pose proof (scalar_exact_board_compressed_misa s h sys initial Hboundary Hinitial_misa) as HC.
    assert (Htarget_even : @access_vec_dec 64 (bv_add (hart_pc h_read) (sext64 imm21)) 0 = Z_to_bv 1 0)
      by (apply rvc_jump_target_even; exact Heven).
    destruct (rvc_execute_jal_halfword_exact reject_effects h_read initial imm21 rvc_x0 2
      (fun T e st => eq_refl) (R_hart_pc _ _ Hinitial) (R_hart_xregs _ _ Hinitial)
      Hfall Htarget_even HC) as (te & Hexec).
    change (bv_add (hart_pc h_read) (sext64 imm21)) with next in Hexec.
    rewrite Hfall in Hexec.
    exists te. apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
    exact Hexec.
  - intro Hsrc_step.
    eapply StepUsing_Jump with (ins := source_insn) (rd := rvc_x0).
    + exact Hwait.
    + exact Hnone.
    + exact Hsrc_step.
    + left. exists (sext64 (rvc_jump_delta half)). split; [reflexivity|].
      unfold next, imm21. now rewrite sext64_sign_extend_21.
Qed.

Theorem scalar_exact_board_c_j_from_matched_fetch `{FloatOps}
    sys h s step_no txns half tlb ic fetched fetch_trace :
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let imm21 := @Sail.sign_extend' 12 21 (rvc_jump_delta half) in
  let next := bv_add (hart_pc h) (sext64 imm21) in
  let h_final := rvc_control_hart h tlb ic rvc_x0 (Some next) in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  bv_extract 0 2 half = Z_to_bv 2 1 ->
  bv_extract 13 3 half = Z_to_bv 3 5 ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched fetch_trace ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    sail_macro_step handle step_no false (fun _ => true) s (board_memory sys) false
      final (board_memory sys_final) trace /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final.
Proof.
  intros sampled imm21 next h_final sys_final Hboundary Hwait Hnone Hq Hf Hmatch Htrace.
  destruct (scalar_exact_board_c_j_from_matched_fetch_with_controls sys h s step_no txns half tlb ic fetched fetch_trace
    Hboundary Hwait Hnone Hq Hf Hmatch Htrace) as (final & trace & _ & Hrun & _ & Hclock & Hnext & _).
  exists final, trace. exact (conj Hrun (conj Hclock Hnext)).
Qed.

Theorem scalar_exact_board_c_zero_branch_from_matched_fetch_with_controls `{FloatOps}
    sys h s step_no txns half tlb ic fetched fetch_trace (neq : bool) :
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let imm13 := @Sail.sign_extend' 9 13 (rvc_branch_delta half) in
  let rs1 := rvc_reg (bv_extract 7 3 half) in
  let op := if neq then ST.BNE else ST.BEQ in
  let taken := eval_branch (vm_bop op) (read_xreg h rs1) (read_xreg h rvc_x0) in
  let redirect := if taken then Some (bv_add (hart_pc h) (sext64 imm13)) else None in
  let h_final := rvc_control_hart h tlb ic rvc_x0 redirect in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  bv_extract 0 2 half = Z_to_bv 2 1 ->
  bv_extract 13 3 half = Z_to_bv 3 (if neq then 7 else 6) ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched fetch_trace ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      h (sys_ram sys) (mkHartMacroObservation HRetired txns) h_final (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true) s (board_memory sys) false
      final (board_memory sys_final) trace /\
    sail_macro_observes_hart_outcome handle step_no false s (board_memory sys)
      false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros sampled imm13 rs1 op taken redirect h_final sys_final Hboundary Hwait Hnone Hq Hf Hmatch Htrace.
  destruct Hmatch as (Hsrc & Hbus & _ & Hsail & _ & Hcache & Hframe).
  set (imm8 := rvc_branch_imm8 half).
  set (sail_insn := if neq then ST.C_BNEZ (imm8, ST.Cregidx (bv_extract 7 3 half))
                           else ST.C_BEQZ (imm8, ST.Cregidx (bv_extract 7 3 half))).
  set (redirected := ST.BTYPE (imm13, ST.Regidx rvc_x0, ST.Regidx rs1, op)).
  set (source_insn := I_Branch (if neq then BrNE else BrEQ) rs1 rvc_x0
    (sext64 (rvc_branch_delta half))).
  set (h_read := set_icache (set_tlb h tlb) ic).
  assert (Hsource_decode : decode16 half = Some source_insn)
    by (exact (source_rvc_zero_branch_decode half neq Hq Hf)).
  assert (Hlower : Sail.execute sail_insn = ST.returnM (ST.ExecuteAs redirected)).
  { unfold sail_insn, redirected, imm13, imm8, op, rs1.
    rewrite sail_rvc_zero_branch_redirect, rvc_branch_delta_concat, sail_creg2reg_idx_eq.
    change (ST.Regidx rvc_x0) with Sail.zreg.
    destruct neq; reflexivity. }
  refine (scalar_exact_board_optional_redirect_write_from_fetch_with_controls 0x80000000 sys h s step_no
    2 (zext32 half) source_insn redirected (ST.F_RVC half)
    rvc_x0 (bv_add_Z (hart_pc h) 2) redirect tlb ic txns Hboundary Hwait Hnone _ _ _ _ Htrace).
  - intros _ _ _ _. rewrite Hsource_decode in Hsrc.
    split; [exact Hsrc|]. split; [exact Hbus|].
    exists fetched, fetch_trace. exact (conj Hsail (conj Hcache Hframe)).
  - intros ss body_in result td tf te _ Hmisa_fetched Hlanding Hdispatch Hfetch Hexec.
    pose proof (scalar_exact_board_compressed_misa s h sys body_in Hboundary Hmisa_fetched) as HC.
    refine (scalar_exact_board_rvc_control_dispatch sys ss body_in step_no half sail_insn
      redirected result td tf te HC _ Hlower Hlanding Hdispatch Hfetch Hexec).
    exact (sail_decode_c_zero_branch_runs reject_effects body_in half neq HC Hq Hf).
  - intros initial Hinitial Hfall Hinitial_misa Heven.
    pose proof (scalar_exact_board_compressed_misa s h sys initial Hboundary Hinitial_misa) as HC.
    assert (Htarget_even : taken = true ->
      @access_vec_dec 64 (bv_add (hart_pc h_read) (sext64 imm13)) 0 = Z_to_bv 1 0)
      by (intros _; apply rvc_branch_target_even; exact Heven).
    destruct (rvc_execute_branch_halfword_exact reject_effects h_read initial imm13 rs1 rvc_x0 op 2
      (fun T e st => eq_refl) (R_hart_pc _ _ Hinitial) (R_hart_xregs _ _ Hinitial)
      Hfall Htarget_even (fun _ => HC)) as (te & Hexec).
    change (eval_branch (vm_bop op) (read_xreg h_read rs1) (read_xreg h_read rvc_x0))
      with taken in Hexec.
    exists te. apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
    change (sail_run (with_registers reject_effects)
      (Sail.execute_BTYPE imm13 (ST.Regidx rvc_x0) (ST.Regidx rs1) op) initial Sail.RETIRE_SUCCESS
      (match redirect with Some pc => put_sail_nextpc initial pc | None => initial end) te).
    unfold redirect. destruct taken; exact Hexec.
  - intro Hsrc_step.
    assert (Hnext : (match redirect with Some pc => pc | None => bv_add_Z (hart_pc h) 2 end) =
      if eval_branch (if neq then BrNE else BrEQ) (read_xreg h rs1) (read_xreg h rvc_x0)
      then bv_add (hart_pc h) (sext64 (rvc_branch_delta half)) else bv_add_Z (hart_pc h) 2).
    { assert (Hop_eq : vm_bop op = (if neq then BrNE else BrEQ))
        by (unfold op; destruct neq; reflexivity).
      unfold redirect. unfold taken at 1. rewrite Hop_eq.
      destruct (eval_branch (if neq then BrNE else BrEQ) (read_xreg h rs1) (read_xreg h rvc_x0));
        [|reflexivity]. unfold imm13. now rewrite sext64_sign_extend_13. }
    refine (eq_rect_r (fun pc => hart_step_using translate_addr_direct
      (HartOutcome * HartEvent)%type (fun outcome event => (outcome, event))
      cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      h (HRetired, HBus txns) (retire_to h_read pc)) _ Hnext).
    eapply StepUsing_Branch; [exact Hwait|exact Hnone|exact Hsrc_step].
Qed.

Theorem scalar_exact_board_c_zero_branch_from_matched_fetch `{FloatOps}
    sys h s step_no txns half tlb ic fetched fetch_trace (neq : bool) :
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let imm13 := @Sail.sign_extend' 9 13 (rvc_branch_delta half) in
  let rs1 := rvc_reg (bv_extract 7 3 half) in
  let op := if neq then ST.BNE else ST.BEQ in
  let taken := eval_branch (vm_bop op) (read_xreg h rs1) (read_xreg h rvc_x0) in
  let redirect := if taken then Some (bv_add (hart_pc h) (sext64 imm13)) else None in
  let h_final := rvc_control_hart h tlb ic rvc_x0 redirect in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  bv_extract 0 2 half = Z_to_bv 2 1 ->
  bv_extract 13 3 half = Z_to_bv 3 (if neq then 7 else 6) ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched fetch_trace ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    sail_macro_step handle step_no false (fun _ => true) s (board_memory sys) false
      final (board_memory sys_final) trace /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final.
Proof.
  intros sampled imm13 rs1 op taken redirect h_final sys_final Hboundary Hwait Hnone Hq Hf Hmatch Htrace.
  destruct (scalar_exact_board_c_zero_branch_from_matched_fetch_with_controls sys h s step_no txns half tlb ic fetched fetch_trace
    neq Hboundary Hwait Hnone Hq Hf Hmatch Htrace) as (final & trace & _ & Hrun & _ & Hclock & Hnext & _).
  exists final, trace. exact (conj Hrun (conj Hclock Hnext)).
Qed.

Theorem scalar_exact_board_rvc_indirect_jump_from_matched_fetch_with_controls `{FloatOps}
    sys h s step_no txns half tlb ic fetched fetch_trace (link : bool) :
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let rs := bv_extract 7 5 half in
  let rd := rvc_indirect_jump_rd link in
  let next := sail_jalr_target (read_xreg h rs) (Z_to_bv 12 0) in
  let h_final := rvc_control_hart h tlb ic rd (Some next) in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  bv_extract 12 4 half = Z_to_bv 4 (if link then 9 else 8) ->
  bv_extract 0 7 half = Z_to_bv 7 2 ->
  bv_unsigned (bv_extract 7 5 half) <> 0 ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched fetch_trace ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      h (sys_ram sys) (mkHartMacroObservation HRetired txns) h_final (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true) s (board_memory sys) false
      final (board_memory sys_final) trace /\
    sail_macro_observes_hart_outcome handle step_no false s (board_memory sys)
      false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros sampled rs rd next h_final sys_final Hboundary Hwait Hnone Htop Hlow Hrs Hmatch Htrace.
  destruct Hmatch as (Hsrc & Hbus & _ & Hsail & _ & Hcache & Hframe).
  set (imm := Z_to_bv 12 0).
  set (sail_insn := rvc_indirect_jump_instruction link rs).
  set (redirected := ST.JALR (imm, ST.Regidx rs, ST.Regidx rd)).
  set (source_insn := I_JALR rd rs (Z_to_bv 64 0)).
  set (h_read := set_icache (set_tlb h tlb) ic).
  pose proof (rvc_indirect_jump_raw_encoding half link Htop Hlow) as Hraw.
  fold rs in Hraw.
  assert (Hsource_decode : decode16 half = Some source_insn).
  { rewrite <- Hraw at 1. exact (source_rvc_indirect_jump_decode link rs Hrs). }
  assert (Hlower : Sail.execute sail_insn = ST.returnM (ST.ExecuteAs redirected)).
  { exact (sail_rvc_indirect_jump_redirect link rs). }
  refine (scalar_exact_board_optional_redirect_write_from_fetch_with_controls 0x80000000 sys h s step_no
    2 (zext32 half) source_insn redirected (ST.F_RVC half)
    rd (bv_add_Z (hart_pc h) 2) (Some next) tlb ic txns Hboundary Hwait Hnone _ _ _ _ Htrace).
  - intros _ _ _ _. rewrite Hsource_decode in Hsrc.
    split; [exact Hsrc|]. split; [exact Hbus|].
    exists fetched, fetch_trace. exact (conj Hsail (conj Hcache Hframe)).
  - intros ss body_in result td tf te _ Hmisa_fetched Hlanding Hdispatch Hfetch Hexec.
    pose proof (scalar_exact_board_compressed_misa s h sys body_in Hboundary Hmisa_fetched) as HC.
    refine (scalar_exact_board_rvc_control_dispatch sys ss body_in step_no half sail_insn
      redirected result td tf te HC _ Hlower Hlanding Hdispatch Hfetch Hexec).
    rewrite (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) in Hmisa_fetched.
    pose proof (sail_decode_rvc_indirect_jump_configured body_in link rs Hmisa_fetched Hrs) as Hdecode.
    now rewrite Hraw in Hdecode.
  - intros initial Hinitial Hfall Hinitial_misa Heven.
    pose proof (scalar_exact_board_compressed_misa s h sys initial Hboundary Hinitial_misa) as HC.
    destruct (execute_jalr_halfword_exact reject_effects h_read initial imm rs rd 2
      (fun T e st => eq_refl) (R_hart_pc _ _ Hinitial) (R_hart_xregs _ _ Hinitial)
      Hfall HC) as (te & Hexec).
    change (sail_jalr_target (read_xreg h_read rs) imm) with next in Hexec.
    rewrite Hfall in Hexec.
    exists te. apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
    exact Hexec.
  - intro Hsrc_step.
    eapply StepUsing_Jump with (ins := source_insn) (rd := rd).
    + exact Hwait.
    + exact Hnone.
    + exact Hsrc_step.
    + right. exists rs, (Z_to_bv 64 0). split; [reflexivity|].
      unfold next. rewrite jalr_target_eq. reflexivity.
Qed.

Theorem scalar_exact_board_rvc_indirect_jump_from_matched_fetch `{FloatOps}
    sys h s step_no txns half tlb ic fetched fetch_trace (link : bool) :
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let rs := bv_extract 7 5 half in
  let rd := rvc_indirect_jump_rd link in
  let next := sail_jalr_target (read_xreg h rs) (Z_to_bv 12 0) in
  let h_final := rvc_control_hart h tlb ic rd (Some next) in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  bv_extract 12 4 half = Z_to_bv 4 (if link then 9 else 8) ->
  bv_extract 0 7 half = Z_to_bv 7 2 ->
  bv_unsigned (bv_extract 7 5 half) <> 0 ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched fetch_trace ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    sail_macro_step handle step_no false (fun _ => true) s (board_memory sys) false
      final (board_memory sys_final) trace /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final.
Proof.
  intros sampled rs rd next h_final sys_final Hboundary Hwait Hnone Htop Hlow Hrs Hmatch Htrace.
  destruct (scalar_exact_board_rvc_indirect_jump_from_matched_fetch_with_controls sys h s step_no txns half tlb ic fetched fetch_trace
    link Hboundary Hwait Hnone Htop Hlow Hrs Hmatch Htrace) as (final & trace & _ & Hrun & _ & Hclock & Hnext & _).
  exists final, trace. exact (conj Hrun (conj Hclock Hnext)).
Qed.

Definition scalar_exact_board_rvc_control_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists half fetched trace,
    scalar_compressed_control_encoding half /\
    sail_run handle (Sail.fetch tt)
      (sampled, mem) (ST.F_RVC half) (fetched, mem) trace).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Local Lemma scalar_exact_board_rvc_control_finish i sys h s tlb ic rd redirect final trace :
  let h_final := rvc_control_hart h tlb ic rd redirect in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
  related sys h s ->
  icache_byte_matches_ram (sys_ram sys) ic ->
  sail_macro_step handle (input_step_no i) false (fun _ => true) s (board_memory sys)
    false final (board_memory sys_final) trace ->
  scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys_final h_final final ->
  R_scalar_exact_board_boundary 0x80000000 sys_final h_final final ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros h_final sys_final (Hreach & _ & _) Hicache Hrun [[Hschedule _ _] _] Hexact.
  exists sys_final, h_final, final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h_final)).
    unfold h_final, rvc_control_hart, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache.
Qed.

Theorem scalar_exact_board_rvc_control_round i sys h s :
  related sys h s ->
  scalar_exact_board_rvc_control_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (_ & _ & Hactive & Hdispatch & half & actual_fetched & actual_trace & Hencoding & Hactual).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hlookup.
  assert (Hwait : hart_wait h = false).
  { exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive). }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  pose proof Hreach as Hprofile. unfold scalar_board_reset_sys in Hprofile.
  destruct (reachable_scalar_board_hart_profile 0x80000000 ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys h Hprofile Hlookup) as (_ & Hpaging & Hsatp & _ & Hpmp).
  destruct (reachable_board_current_pc_bit0_clear board ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys eq_refl Hprofile) as [_ Hpc].
  pose proof (scalar_pc_half_alignment_of_bit0_clear (hart_pc h) (Hpc 0%nat h Hlookup)) as Haligned.
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hpmp Hcoherent Haligned)
    as (txns & source & result & tlb & fetched & canonical & Htrace & Hmatch).
  pose proof Hmatch as (Hsource & Hbus & Hagree & Hcanonical & _).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcanonical Hactual) as (Hresult & _ & _).
  rewrite Hresult in Hagree, Hmatch. inversion Hagree; subst.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 2 (zext32 half) (decode16 half)
    tlb ic (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus) as [Hicache _].
  assert (Hjump : scalar_compressed_indirect_control_encoding half ->
    exists sys' h' final trace,
      clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
      sail_macro_step handle (input_step_no i) false (fun _ => true)
        s (board_memory sys) false final (board_memory sys') trace /\
      related sys' h' final).
  { intros (Hlow & Hrs & Htop).
    assert (Hlink : exists link : bool, bv_extract 12 4 half = Z_to_bv 4 (if link then 9 else 8)).
    { destruct Htop as [Hjr | Hjalr]; [exists false | exists true]; assumption. }
    destruct Hlink as (link & Htop_link).
    destruct (scalar_exact_board_rvc_indirect_jump_from_matched_fetch sys h s (input_step_no i)
      txns half tlb ic fetched canonical link Hboundary Hwait Hnone Htop_link Hlow Hrs Hmatch Htrace)
      as (final & trace & Hrun & Hclocked & Hexact).
    eapply scalar_exact_board_rvc_control_finish; eassumption. }
  destruct Hencoding as [(Hq & [Hj | Hbranch]) | Hindirect].
  - destruct (scalar_exact_board_c_j_from_matched_fetch sys h s (input_step_no i)
      txns half tlb ic fetched canonical Hboundary Hwait Hnone Hq Hj Hmatch Htrace)
      as (final & trace & Hrun & Hclocked & Hexact).
    eapply scalar_exact_board_rvc_control_finish; eassumption.
  - assert (Hneq : exists neq : bool, bv_extract 13 3 half = Z_to_bv 3 (if neq then 7 else 6)).
    { destruct Hbranch as [Hbeq | Hbne]; [exists false | exists true]; assumption. }
    destruct Hneq as (neq & Hfunct3).
    destruct (scalar_exact_board_c_zero_branch_from_matched_fetch sys h s (input_step_no i)
      txns half tlb ic fetched canonical neq Hboundary Hwait Hnone Hq Hfunct3 Hmatch Htrace)
      as (final & trace & Hrun & Hclocked & Hexact).
    eapply scalar_exact_board_rvc_control_finish; eassumption.
  - exact (Hjump Hindirect).
Qed.

End Replay.
