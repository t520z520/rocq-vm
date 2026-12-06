(** * Reachable board dispatch for a raw, Bare CLINT mtime LOAD *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode Sv39 FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge LrScEquiv WfiBoundary
  ActualResetRHart ScalarAccessBoardInitialBare ScalarAccessBoardBoundary
  ScalarAccessBoardReservationProfile ScalarAccessBoardClockSchedule ScalarAccessBoardFetchReplay
  ScalarAccessBoardReachableProfile ScalarAccessPointerMask
  ScalarAccessBoardMtimeRawFetch ScalarAccessBoardMtimeFromFetch.

Open Scope Z_scope.

Definition scalar_board_mtime_addr : paddr := Z_to_bv 64 0x0200BFF8.

Theorem scalar_sail_board_dispatch_reachable_mtime_load `{FloatOps}
    initial_ram disk sectors sys h s step_no txns raw rd rs delta tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
  decode32 raw = Some (I_Load W8 true rd rs delta) ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  bv_add (read_xreg h rs) delta = scalar_board_mtime_addr ->
  eff = PrivM ->
  scalar_pmm_disabled s PrivM ->
  pmp_check (csr_pmp cs) eff scalar_board_mtime_addr W8 AccLoad = true ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board cs eff Hreach Hprofile Hwait Hnone Hop Hdecode Hreplay Hhartid Haddr Hmachine Hpmm Hallow.
  pose proof (proj1 (proj1 (proj1 Hprofile))) as Hboundary.
  pose proof (proj2 Hprofile) as Hreservation.
  pose proof (scalar_boundary_hart0 _ _ _ Hboundary) as Hlookup.
  unfold scalar_board_reset_sys in Hreach.
  destruct (reachable_scalar_board_hart_profile 0x80000000 ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys h Hreach Hlookup) as (_ & Hpaging & Hsatp & Hstatus & Hlegal).
  destruct (scalar_board_raw_clint_w8_fetch sys h s txns raw rd rs delta tlb ic
    (proj1 Hprofile) Hop Hdecode Hreplay)
    as (imm & Hdelta & HS & Hsource & Hrange & Hroute & Hmatch & Hcycle & Hretire).
  rewrite Hdelta in Haddr.
  assert (Hpmm_eff : scalar_pmm_disabled s eff) by now rewrite Hmachine.
  destruct (scalar_sail_board_mtime_load_macro_with_frames_from_fetch 0x80000000 sys h s step_no
    imm rs rd raw tlb ic txns Hboundary HS Hwait Hnone Hsource Hrange Hroute Hmatch Hhartid Haddr
    Hmachine Hstatus Hpaging Hsatp Hpmm_eff Hlegal Hallow Hcycle Hretire)
    as (final & trace & _ & _ & _ & Hrun & _ & Hcontrols & Hfinal_wait & Hsource_res & Hsail_res).
  eexists _, _, final. split.
  - exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hrun Hcontrols).
  - split; [now apply R_wfi_boundary_active|].
    unfold R_sail_reservation in *. now rewrite Hsource_res, Hsail_res.
Qed.
