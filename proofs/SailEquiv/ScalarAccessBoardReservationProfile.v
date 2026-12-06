(** * Relate the active reservation at scalar-board reset and instruction boundaries *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate
  HartStateEquiv LrScEquiv ClintEquiv_Profile SigEquiv
  ActualResetRHart ScalarAccessBoardInitialBare ScalarAccessBoardInitialBoundary
  ScalarAccessBoardBoundary ScalarAccessBoardClockProfile ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardLrReservationState ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude
  ScalarAccessBoardTranslationProfile ScalarAccessBoardSoftwareMip
  IrqEquivSourceMipBridge SailMacro SailScalarPhysicalBus
  ScalarAccessBoardTraceRegisterFrame.

Open Scope Z_scope.

Definition R_scalar_board_reservation_boundary sys h s : Prop :=
  R_scalar_board_reachable_profile sys h s /\ R_sail_reservation (hart_reservation h) s.

Lemma scalar_board_reservation_at_reset ram_size :
  R_sail_reservation (hart_reservation scalar_board_reset_hart) (scalar_board_reset_sail_state ram_size).
Proof.
  unfold R_sail_reservation, scalar_board_reset_sail_state, scalar_actual_reset_board_state.
  do 10 rewrite register_lookup_set_other by reflexivity.
  change (ST.register_lookup sail_reservation_addr_reg ActualResetRHart.actual_reset_final = None).
  vm_compute. reflexivity.
Qed.

Theorem scalar_board_reservation_boundary_from_reset ram_size ram disk sectors :
  4 <= ram_size <= 0x80000000 ->
  R_scalar_board_reservation_boundary (scalar_board_reset_sys ram_size ram disk sectors)
    scalar_board_reset_hart (scalar_board_reset_sail_state ram_size).
Proof.
  intro Hsize. split.
  - now apply scalar_board_reachable_profile_from_reset.
  - apply scalar_board_reservation_at_reset.
Qed.

Local Lemma scalar_related_source_reservation_irrelevant h s reservation :
  R_hart (set_reservation h reservation) s -> R_hart h s.
Proof.
  destruct h.
  destruct 1 as [Hp Hx Hpriv Hmc Hsc Hex Hcnt Hci Hfp Hfc Hpmp Hw Hb].
  constructor; try assumption. destruct Hb; constructor; assumption.
Qed.

Theorem scalar_board_relation_ignores_sail_reservation sys h s reservation :
  R_scalar_board_boundary sys h s ->
  R_scalar_board_boundary sys h (scalar_sail_set_reservation s reservation).
Proof.
  intros [Hsingle Hhart0 Hbuffer Hhart Hdevices Hcache Hcontrols Hmip].
  pose proof (fun reg Hother => scalar_sail_reservation_lookup_other reg s reservation Hother)
    as Hframe.
  constructor; try assumption.
  - eapply scalar_related_source_reservation_irrelevant.
    now apply scalar_R_hart_set_reservation.
  - destruct Hdevices as [[Hmsip Hcmp Htime] Hsig].
    constructor.
    + constructor; rewrite Hframe by discriminate; assumption.
    + unfold R_sail_sig in *. now rewrite !Hframe by discriminate.
  - apply (scalar_direct_cache_lookup_frame (hart_tlb h) s); [|exact Hcache].
    apply Hframe. discriminate.
  - destruct Hcontrols. constructor; rewrite Hframe by discriminate; assumption.
  - eapply (scalar_software_mip_frame_congr (hart_csr h) (hart_csr h) s).
    + reflexivity.
    + reflexivity.
    + unfold sail_mip_raw. exact (Hframe SailIrqUpdate.r_mip ltac:(discriminate)).
    + exact Hmip.
Qed.

Theorem scalar_board_clock_misa_relation_admits_mismatched_reservation sys h s :
  R_scalar_board_reachable_profile sys h s ->
  exists altered,
    R_scalar_board_reachable_profile sys h altered /\
    ~ R_sail_reservation (hart_reservation h) altered.
Proof.
  intros [[Hbound [Hcycle Hretire]] Hmisa].
  set (other := match hart_reservation h with Some _ => None | None => Some (Z_to_bv 64 0) end).
  exists (scalar_sail_set_reservation s other). split.
  - split; [split | exact Hmisa].
    + now apply scalar_board_relation_ignores_sail_reservation.
    + split; rewrite scalar_sail_reservation_lookup_other by discriminate; assumption.
  - unfold R_sail_reservation, scalar_sail_set_reservation.
    rewrite register_lookup_set_same. unfold other.
    destruct (hart_reservation h); discriminate.
Qed.

(** An instruction that keeps the source reservation and whose generated
    macro never writes the reservation register preserves the relation. *)
Theorem scalar_board_preserves_reservation_from_macro_trace board step_no exit_wait tick
    h s mem waiting h' s' mem' trace :
  R_sail_reservation (hart_reservation h) s ->
  hart_reservation h' = hart_reservation h ->
  sail_macro_step (sail_scalar_physical_effects board) step_no exit_wait tick
    s mem waiting s' mem' trace ->
  Forall (sail_event_preserves_register sail_reservation_addr_reg) trace ->
  R_sail_reservation (hart_reservation h') s'.
Proof.
  unfold sail_macro_step, R_sail_reservation.
  intros Hreservation Hsame Hrun Hframe. rewrite Hsame.
  exact (eq_trans (sail_scalar_trace_preserves_register board sail_reservation_addr_reg
    _ _ _ _ _ _ Hrun Hframe) Hreservation).
Qed.
