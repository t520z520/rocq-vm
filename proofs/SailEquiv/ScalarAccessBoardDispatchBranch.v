(** * Conditional branch retirement from the clocked board fetch interface *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv LrScEquiv
  WfiBoundary ClockBridge JumpAlignment ExecEquiv_Branch DecodeEquiv_Branch IrqEquivTimerProfile
  IrqEquivUpdateFull ScalarAccessUpdateMip ScalarAccessBranchRawDecode
  ScalarAccessBoardBranch ScalarAccessBoardFetchReplay ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile ScalarAccessBoardReservationProfile.

Open Scope Z_scope.

Theorem scalar_sail_board_dispatch_branch `{FloatOps}
    sys h s step_no txns op imm12 rs1 rs2 raw tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  raw = encode_branch op imm12 rs1 rs2 ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board cfg irqs mtime [Hprofile Hreservation] Hwait Hnone Hraw Hreplay.
  subst raw.
  pose proof (proj1 Hreplay) as Htrace.
  pose proof (scalar_board_fetch_replay_base_run sys h txns _ tlb ic Hreplay) as Hfetch.
  rewrite vm_decode_branch in Hfetch.
  pose proof (scalar_board_reachable_profile_misa sys h s Hprofile) as Hmisa.
  destruct (scalar_board_reachable_profile_guards sys h s Hprofile) as
    (Hzero & _ & _ & _ & _ & _ & _ & _ & HS & _).
  assert (HC : sail_misa_c_enabled s).
  { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa s) = Z_to_bv 1 1).
    rewrite Hmisa. apply bv_eq. reflexivity. }
  set (irq := sail_mip_before_callback s).
  assert (Hzero_irq : scalar_board_clock_filters_clear irq).
  { unfold irq. destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear irq (ST.register_lookup sail_priv_reg irq)
    Hzero_irq) as [Hcycle Hretire].
  destruct (scalar_sail_board_branch_macro_frames_from_fetch 0x80000000 sys h s step_no
    op imm12 rs1 rs2 tlb ic txns (proj1 (proj1 Hprofile)) HS Hwait Hnone
    (fun _ => or_intror HC) Hfetch Htrace Hcycle Hretire)
    as (final & trace & _ & _ & _ & Hround & _ & _ & Hcontrols & Hreserve).
  eexists _, _, final.
  refine (conj (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hround Hcontrols) _).
  split.
  - apply R_wfi_boundary_active. exact Hwait.
  - unfold R_sail_reservation in *. now rewrite Hreserve.
Qed.

Theorem scalar_sail_board_dispatch_raw_branch `{FloatOps}
    sys h s step_no txns op rs1 rs2 imm raw tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x63 ->
  decode32 raw = Some (I_Branch op rs1 rs2 imm) ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board cfg irqs mtime Hprofile Hwait Hnone Hopcode Hdecode Hreplay.
  destruct (scalar_branch_raw_decode raw op rs1 rs2 imm Hopcode Hdecode)
    as (sop & imm12 & Hraw & _ & _).
  exact (scalar_sail_board_dispatch_branch sys h s step_no txns sop imm12
    rs1 rs2 raw tlb ic Hprofile Hwait Hnone Hraw Hreplay).
Qed.
