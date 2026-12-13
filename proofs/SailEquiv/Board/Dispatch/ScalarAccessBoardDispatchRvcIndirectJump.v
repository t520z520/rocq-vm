(** * Clocked board dispatch for compressed C.JR and C.JALR *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv LrScEquiv
  WfiBoundary PCBridge XRegBridge JumpAlignment SailIrqUpdate IrqEquivTimerProfile
  ClockBridge FenceEquiv PrivEquiv_MretSretMacro SailPhysicalBus SailScalarPhysicalBus
  ExecEquiv_Jump HalfwordJumpCompositionJalr ScalarAccessRvcControlDecode
  ScalarAccessRvcIndirectJumpDecode ScalarAccessBoardRvcControlMacro
  ScalarAccessBoardFetchReplay ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_dispatch_rvc_indirect_jump `{FloatOps}
    sys h s step_no txns half tlb ic (link : bool) :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  bv_extract 12 4 half = Z_to_bv 4 (if link then 9 else 8) ->
  bv_extract 0 7 half = Z_to_bv 7 2 ->
  bv_unsigned (bv_extract 7 5 half) <> 0 ->
  scalar_board_fetch_replay sys h txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
    (ST.F_RVC half) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hprofile Hwait Hnone Htop Hlow Hrs [Htrace [_ Hreplay]].
  pose proof (scalar_board_reachable_profile_misa sys h s (proj1 Hprofile)) as Hmisa.
  set (rs := bv_extract 7 5 half).
  set (imm := Z_to_bv 12 0).
  set (rd := rvc_indirect_jump_rd link).
  set (insn := rvc_indirect_jump_instruction link rs).
  set (redirected := ST.JALR (imm, ST.Regidx rs, ST.Regidx rd)).
  set (source_insn := I_JALR rd rs (Z_to_bv 64 0)).
  set (next_pc := sail_jalr_target (read_xreg h rs) imm).
  set (h_read := set_icache (set_tlb h tlb) ic).
  pose proof (rvc_indirect_jump_raw_encoding half link Htop Hlow) as Hraw.
  fold rs in Hraw.
  assert (Hsource_decode : decode16 half = Some source_insn).
  { rewrite <- Hraw at 1. exact (source_rvc_indirect_jump_decode link rs Hrs). }
  eapply (scalar_sail_board_clocked_rvc_control_with_link_from_fetch 0x80000000 sys h s step_no
    source_insn redirected half rd next_pc tlb ic txns Hprofile Hwait Hnone).
  - intros sampled Hhart Hcache Hcontrols.
    destruct (Hreplay sampled Hhart Hcache Hcontrols)
      as (Hsrc & Hbus & fetched & tf & Hsail & _ & Htlb & Hframe).
    rewrite Hsource_decode in Hsrc.
    split; [exact Hsrc|]. split; [exact Hbus|].
    exists fetched, tf. exact (conj Hsail (conj Htlb Hframe)).
  - intros sampled fetched body td tf te _ Hmisa_fetched Hlanding Hdispatch Hfetch Hexec.
    rewrite Hmisa in Hmisa_fetched.
    assert (HC : sail_misa_c_enabled fetched).
    { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa fetched) = Z_to_bv 1 1).
      rewrite Hmisa_fetched. apply bv_eq. reflexivity. }
    pose proof (sail_decode_rvc_indirect_jump_configured fetched link rs Hmisa_fetched Hrs) as Hdecode.
    rewrite Hraw in Hdecode.
    assert (Hreenter : sail_run (sail_scalar_physical_effects board)
      (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
      (sampled, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) false
      (sampled, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) []).
    { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
    exact (rvc_control_run_hart_active board
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
      sampled fetched step_no half insn redirected Sail.RETIRE_SUCCESS body false
      td [] tf te HC Hdecode (sail_rvc_indirect_jump_redirect link rs)
      Hdispatch Hreenter Hfetch Hlanding Hexec).
  - intros initial Hinitial Hfall Hinitial_misa _.
    assert (HC : sail_misa_c_enabled initial).
    { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa initial) = Z_to_bv 1 1).
      rewrite Hinitial_misa, Hmisa. apply bv_eq. reflexivity. }
    destruct (execute_jalr_halfword_exact reject_effects h_read initial imm rs rd 2
      (fun T e st => eq_refl) (R_hart_pc _ _ Hinitial) (R_hart_xregs _ _ Hinitial)
      Hfall HC) as (te & Hexec).
    assert (Htarget : sail_jalr_target (read_xreg h_read rs) imm = next_pc) by reflexivity.
    rewrite Htarget in Hexec.
    set (jumped := put_sail_nextpc initial next_pc).
    rewrite Hfall in Hexec.
    exists jumped, te. split; [exact Hexec|].
    split; [now apply R_hart_put_sail_nextpc|].
    split; [apply sail_nextpc_put_nextpc|].
    intros r Hneq. unfold jumped, put_sail_nextpc.
    apply register_lookup_set_other. now apply FenceEquiv.register_beq_false_of_neq.
  - intro Hsrc.
    eapply StepUsing_Jump with (ins := source_insn) (rd := rd).
    + exact Hwait.
    + exact Hnone.
    + exact Hsrc.
    + right. exists rs, (Z_to_bv 64 0). split; [reflexivity|].
      unfold next_pc. rewrite jalr_target_eq. reflexivity.
  - exact Htrace.
Qed.

Corollary scalar_sail_board_dispatch_c_jr `{FloatOps} sys h s step_no txns half tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  bv_extract 12 4 half = Z_to_bv 4 8 ->
  bv_extract 0 7 half = Z_to_bv 7 2 ->
  bv_unsigned (bv_extract 7 5 half) <> 0 ->
  scalar_board_fetch_replay sys h txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
    (ST.F_RVC half) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hprofile Hwait Hnone Htop Hlow Hrs Hfetch.
  exact (scalar_sail_board_dispatch_rvc_indirect_jump sys h s step_no txns half tlb ic false
    Hprofile Hwait Hnone Htop Hlow Hrs Hfetch).
Qed.

Corollary scalar_sail_board_dispatch_c_jalr `{FloatOps} sys h s step_no txns half tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  bv_extract 12 4 half = Z_to_bv 4 9 ->
  bv_extract 0 7 half = Z_to_bv 7 2 ->
  bv_unsigned (bv_extract 7 5 half) <> 0 ->
  scalar_board_fetch_replay sys h txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
    (ST.F_RVC half) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hprofile Hwait Hnone Htop Hlow Hrs Hfetch.
  exact (scalar_sail_board_dispatch_rvc_indirect_jump sys h s step_no txns half tlb ic true
    Hprofile Hwait Hnone Htop Hlow Hrs Hfetch).
Qed.
