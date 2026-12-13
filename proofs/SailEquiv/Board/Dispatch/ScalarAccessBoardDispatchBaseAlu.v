(** * Dispatch the matched base ALU encodings through clocked board retirement *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge LrScEquiv WfiBoundary
  DecodedBaseALU RvcBaseHalfwordFamilies ScalarAccessBoardClockSchedule
  ScalarAccessBoardReservationProfile ScalarAccessBoardFetchReplay
  ScalarAccessBoardBaseAluClocked ScalarAccessBoardTranslationProfile
  ScalarAccessDirectTranslationCache ScalarAccessBoardMisaProfile ClockBridge
  HartStateEquiv SailRun SailPhysicalBus SailScalarPhysicalBus.

Open Scope Z_scope.

Theorem scalar_sail_board_dispatch_base_alu `{FloatOps}
    sys h s step_no txns (c : BaseALU) rd raw tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  raw = encode_base_alu c rd ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hprofile Hwait Hnone Hraw Hreplay.
  pose proof (proj1 Hreplay) as Htrace.
  pose proof (scalar_board_fetch_replay_base_run sys h txns raw tlb ic Hreplay) as Hfetch.
  destruct (scalar_sail_board_base_alu_clocked_macro_from_fetch 0x80000000 sys h s step_no
    c rd raw tlb ic txns Hprofile Hwait Hnone Hraw Hfetch Htrace)
    as (s' & trace & _ & _ & _ & Hround & [_ Hreservation] & Hsaved).
  eexists _, _, s'. exact (conj Hround (conj Hsaved Hreservation)).
Qed.
