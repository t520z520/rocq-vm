(** * Clocked board dispatch for RV64 compressed control-flow (C.J, C.BEQZ, C.BNEZ) *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode IntArith FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv LrScEquiv
  WfiBoundary PCBridge XRegBridge JumpAlignment SailIrqUpdate IrqEquivTimerProfile
  ClockBridge FenceEquiv PrivEquiv_MretSretMacro SailPhysicalBus SailScalarPhysicalBus
  ExecEquiv_Branch ScalarAccessRvcControlDecode
  ScalarAccessBoardRvcControlMacro ScalarAccessBoardFetchReplay
  ScalarAccessBoardClockMisaProfile ScalarAccessBoardClockSchedule
  ScalarAccessBoardReservationProfile.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_dispatch_c_j `{FloatOps}
    sys h s step_no txns half tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  bv_extract 0 2 half = Z_to_bv 2 1 ->
  bv_extract 13 3 half = Z_to_bv 3 5 ->
  scalar_board_fetch_replay sys h txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
    (ST.F_RVC half) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hprofile Hwait Hnone Hq Hf [Htrace [_ Hreplay]].
  pose proof (scalar_board_reachable_profile_misa sys h s (proj1 Hprofile)) as Hmisa.
  set (imm11 := rvc_jump_imm11 half).
  set (imm21 := @Sail.sign_extend' 12 21 (rvc_jump_delta half)).
  set (sail_insn := ST.C_J imm11).
  set (redirected := ST.JAL (imm21, ST.Regidx rvc_x0)).
  set (source_insn := I_JAL rvc_x0 (sext64 (rvc_jump_delta half))).
  set (next_pc := bv_add (hart_pc h) (sext64 imm21)).
  set (h_read := set_icache (set_tlb h tlb) ic).
  assert (Hsource_decode : decode16 half = Some source_insn)
    by (exact (source_rvc_jump_decode half Hq Hf)).
  assert (Hlower : Sail.execute sail_insn = ST.returnM (ST.ExecuteAs redirected)).
  { unfold sail_insn, redirected, imm21, imm11.
    rewrite sail_rvc_jump_redirect, rvc_jump_delta_concat.
    change (ST.Regidx rvc_x0) with Sail.zreg. reflexivity. }
  eapply (scalar_sail_board_clocked_rvc_control_from_fetch 0x80000000 sys h s step_no
    source_insn redirected half next_pc tlb ic txns Hprofile Hwait Hnone).
  - intros sampled Hhart Hcache Hcontrols.
    destruct (Hreplay sampled Hhart Hcache Hcontrols)
      as (Hsrc & Hbus & fetched & tf & Hsail & _ & Htlb & Hframe).
    rewrite Hsource_decode in Hsrc.
    split; [exact Hsrc|]. split; [exact Hbus|].
    exists fetched, tf. exact (conj Hsail (conj Htlb Hframe)).
  - intros sampled fetched body td tf te _ Hmisa_fetched Hlanding Hdispatch Hfetch Hexec.
    assert (HC : sail_misa_c_enabled fetched).
    { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa fetched) = Z_to_bv 1 1).
      rewrite Hmisa_fetched, Hmisa. apply bv_eq. reflexivity. }
    assert (Hreenter : sail_run (sail_scalar_physical_effects board)
      (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
      (sampled, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) false
      (sampled, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) []).
    { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
    exact (rvc_control_run_hart_active board
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
      sampled fetched step_no half sail_insn redirected Sail.RETIRE_SUCCESS body false
      td [] tf te HC (sail_decode_c_j_runs reject_effects fetched half HC Hq Hf)
      Hlower Hdispatch Hreenter Hfetch Hlanding Hexec).
  - intros initial Hinitial Hfall Hinitial_misa Heven.
    assert (HC : sail_misa_c_enabled initial).
    { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa initial) = Z_to_bv 1 1).
      rewrite Hinitial_misa, Hmisa. apply bv_eq. reflexivity. }
    assert (Htarget_even : @access_vec_dec 64 (bv_add (hart_pc h_read) (sext64 imm21)) 0 = Z_to_bv 1 0)
      by (apply rvc_jump_target_even; exact Heven).
    destruct (rvc_execute_jal_halfword_exact reject_effects h_read initial imm21 rvc_x0 2
      (fun T e st => eq_refl) (R_hart_pc _ _ Hinitial) (R_hart_xregs _ _ Hinitial)
      Hfall Htarget_even HC) as (te & Hexec).
    change (bv_add (hart_pc h_read) (sext64 imm21)) with next_pc in Hexec.
    rewrite Hfall in Hexec.
    set (jumped := put_sail_nextpc initial next_pc).
    replace (sail_xwrite jumped rvc_x0 (bv_add_Z (hart_pc h) 2)) with jumped in Hexec
      by (unfold sail_xwrite; cbn; reflexivity).
    exists jumped, te. split; [exact Hexec|].
    split; [now apply R_hart_put_sail_nextpc|].
    split; [apply sail_nextpc_put_nextpc|].
    intros r Hneq. unfold jumped, put_sail_nextpc.
    apply register_lookup_set_other. now apply FenceEquiv.register_beq_false_of_neq.
  - intro Hsrc.
    eapply StepUsing_Jump with (ins := source_insn) (rd := rvc_x0).
    + exact Hwait.
    + exact Hnone.
    + exact Hsrc.
    + left. exists (sext64 (rvc_jump_delta half)). split; [reflexivity|].
      unfold next_pc, imm21. now rewrite sext64_sign_extend_21.
  - exact Htrace.
Qed.

Theorem scalar_sail_board_dispatch_c_zero_branch `{FloatOps}
    sys h s step_no txns half tlb ic (neq : bool) :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  bv_extract 0 2 half = Z_to_bv 2 1 ->
  bv_extract 13 3 half = Z_to_bv 3 (if neq then 7 else 6) ->
  scalar_board_fetch_replay sys h txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
    (ST.F_RVC half) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hprofile Hwait Hnone Hq Hf [Htrace [_ Hreplay]].
  pose proof (scalar_board_reachable_profile_misa sys h s (proj1 Hprofile)) as Hmisa.
  set (imm8 := rvc_branch_imm8 half).
  set (imm13 := @Sail.sign_extend' 9 13 (rvc_branch_delta half)).
  set (rs1 := rvc_reg (bv_extract 7 3 half)).
  set (op := if neq then ST.BNE else ST.BEQ).
  set (sail_insn := if neq then ST.C_BNEZ (imm8, ST.Cregidx (bv_extract 7 3 half))
                           else ST.C_BEQZ (imm8, ST.Cregidx (bv_extract 7 3 half))).
  set (redirected := ST.BTYPE (imm13, ST.Regidx rvc_x0, ST.Regidx rs1, op)).
  set (source_insn := I_Branch (if neq then BrNE else BrEQ) rs1 rvc_x0 (sext64 (rvc_branch_delta half))).
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (taken := eval_branch (vm_bop op) (read_xreg h_read rs1) (read_xreg h_read rvc_x0)).
  set (next_pc := if taken then bv_add (hart_pc h_read) (sext64 imm13) else bv_add_Z (hart_pc h) 2).
  assert (Hsource_decode : decode16 half = Some source_insn)
    by (exact (source_rvc_zero_branch_decode half neq Hq Hf)).
  assert (Hlower : Sail.execute sail_insn = ST.returnM (ST.ExecuteAs redirected)).
  { unfold sail_insn, redirected, imm13, imm8, op, rs1.
    rewrite sail_rvc_zero_branch_redirect, rvc_branch_delta_concat, sail_creg2reg_idx_eq.
    change (ST.Regidx rvc_x0) with Sail.zreg.
    destruct neq; reflexivity. }
  eapply (scalar_sail_board_clocked_rvc_control_from_fetch 0x80000000 sys h s step_no
    source_insn redirected half next_pc tlb ic txns Hprofile Hwait Hnone).
  - intros sampled Hhart Hcache Hcontrols.
    destruct (Hreplay sampled Hhart Hcache Hcontrols)
      as (Hsrc & Hbus & fetched & tf & Hsail & _ & Htlb & Hframe).
    rewrite Hsource_decode in Hsrc.
    split; [exact Hsrc|]. split; [exact Hbus|].
    exists fetched, tf. exact (conj Hsail (conj Htlb Hframe)).
  - intros sampled fetched body td tf te _ Hmisa_fetched Hlanding Hdispatch Hfetch Hexec.
    assert (HC : sail_misa_c_enabled fetched).
    { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa fetched) = Z_to_bv 1 1).
      rewrite Hmisa_fetched, Hmisa. apply bv_eq. reflexivity. }
    assert (Hreenter : sail_run (sail_scalar_physical_effects board)
      (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
      (sampled, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) false
      (sampled, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) []).
    { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
    exact (rvc_control_run_hart_active board
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
      sampled fetched step_no half sail_insn redirected Sail.RETIRE_SUCCESS body false
      td [] tf te HC (sail_decode_c_zero_branch_runs reject_effects fetched half neq HC Hq Hf)
      Hlower Hdispatch Hreenter Hfetch Hlanding Hexec).
  - intros initial Hinitial Hfall Hinitial_misa Heven.
    assert (HC : sail_misa_c_enabled initial).
    { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa initial) = Z_to_bv 1 1).
      rewrite Hinitial_misa, Hmisa. apply bv_eq. reflexivity. }
    assert (Htarget_even : taken = true ->
      @access_vec_dec 64 (bv_add (hart_pc h_read) (sext64 imm13)) 0 = Z_to_bv 1 0)
      by (intros _; apply rvc_branch_target_even; exact Heven).
    destruct (rvc_execute_branch_halfword_exact reject_effects h_read initial imm13 rs1 rvc_x0 op 2
      (fun T e st => eq_refl) (R_hart_pc _ _ Hinitial) (R_hart_xregs _ _ Hinitial)
      Hfall Htarget_even (fun _ => HC)) as (te & Hexec).
    change (eval_branch (vm_bop op) (read_xreg h_read rs1) (read_xreg h_read rvc_x0))
      with taken in Hexec.
    set (body := if taken then put_sail_nextpc initial (bv_add (hart_pc h_read) (sext64 imm13)) else initial).
    exists body, te. split; [exact Hexec|].
    split; [unfold body; destruct taken; [now apply R_hart_put_sail_nextpc | exact Hinitial]|].
    split; [unfold body, next_pc; destruct taken; [apply sail_nextpc_put_nextpc | exact Hfall]|].
    intros r Hneq. unfold body. destruct taken; [|reflexivity].
    unfold put_sail_nextpc. apply register_lookup_set_other.
    now apply FenceEquiv.register_beq_false_of_neq.
  - intro Hsrc.
    assert (Hop_eq : vm_bop op = (if neq then BrNE else BrEQ))
      by (unfold op; destruct neq; reflexivity).
    assert (Htaken_eq : taken =
      eval_branch (if neq then BrNE else BrEQ) (read_xreg h rs1) (read_xreg h rvc_x0))
      by (unfold taken; rewrite Hop_eq; reflexivity).
    assert (Hnext_eq : next_pc =
      if eval_branch (if neq then BrNE else BrEQ) (read_xreg h rs1) (read_xreg h rvc_x0)
      then bv_add (hart_pc h) (sext64 (rvc_branch_delta half))
      else bv_add_Z (hart_pc h) 2).
    { unfold next_pc. rewrite <- Htaken_eq. destruct taken; [|reflexivity].
      unfold imm13. now rewrite sext64_sign_extend_13. }
    change (retire_to h_read next_pc) with
      (retire_to (set_icache (set_tlb h tlb) ic) next_pc).
    rewrite Hnext_eq.
    eapply StepUsing_Branch with
      (op := if neq then BrNE else BrEQ) (rs1 := rs1) (rs2 := rvc_x0)
      (imm := sext64 (rvc_branch_delta half)).
    + exact Hwait.
    + exact Hnone.
    + exact Hsrc.
  - exact Htrace.
Qed.

Corollary scalar_sail_board_dispatch_c_beqz `{FloatOps}
    sys h s step_no txns half tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  bv_extract 0 2 half = Z_to_bv 2 1 ->
  bv_extract 13 3 half = Z_to_bv 3 6 ->
  scalar_board_fetch_replay sys h txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
    (ST.F_RVC half) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hprofile Hwait Hnone Hq Hf Hreplay.
  exact (scalar_sail_board_dispatch_c_zero_branch sys h s step_no txns half tlb ic false
    Hprofile Hwait Hnone Hq Hf Hreplay).
Qed.

Corollary scalar_sail_board_dispatch_c_bnez `{FloatOps}
    sys h s step_no txns half tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  bv_extract 0 2 half = Z_to_bv 2 1 ->
  bv_extract 13 3 half = Z_to_bv 3 7 ->
  scalar_board_fetch_replay sys h txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
    (ST.F_RVC half) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hprofile Hwait Hnone Hq Hf Hreplay.
  exact (scalar_sail_board_dispatch_c_zero_branch sys h s step_no txns half tlb ic true
    Hprofile Hwait Hnone Hq Hf Hreplay).
Qed.
