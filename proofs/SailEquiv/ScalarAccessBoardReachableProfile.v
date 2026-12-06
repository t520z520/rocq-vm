(** * Source paging and protection invariants along Sail board schedules *)
From Stdlib Require Import ZArith Relations Relation_Operators.
From stdpp Require Import decidable gmap bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import PmpAddressPreservation SatpModePreservation
  ScalarMstatusModePreservation ScalarPagingProfilePreservation ScalarAccessSourceBoardMacro.

Local Lemma scalar_bus_route_preserves_single_hart board master req response sys sys' :
  bus_route_step board master req sys response sys' ->
  scalar_source_single_hart sys -> scalar_source_single_hart sys'.
Proof.
  destruct 1; intro Hsingle; try exact Hsingle.
  destruct resp; [|exact Hsingle].
  intros hid Hhid.
  change (snoop_all_harts board master req (sys_harts sys) !! hid = None).
  unfold snoop_all_harts. now rewrite map_lookup_imap, (Hsingle hid Hhid).
Qed.

Local Lemma scalar_bus_trace_preserves_single_hart board master ts sys sys' :
  bus_txns_step (bus_route_step board master) ts sys sys' ->
  scalar_source_single_hart sys -> scalar_source_single_hart sys'.
Proof.
  induction 1; intro Hsingle; [exact Hsingle|].
  apply IHbus_txns_step. eapply scalar_bus_route_preserves_single_hart; eassumption.
Qed.

Lemma scalar_sys_step_preserves_single_hart `{FloatOps} board sys event sys' :
  sys_step board sys event sys' ->
  scalar_source_single_hart sys -> scalar_source_single_hart sys'.
Proof.
  destruct 1 as
    [sys hid h h' Hlookup Hstep
    |sys hid h h' txns sys1 Hlookup Hstep Hbus
    |sys req resp blk' sys1 Hprofile Hdevice Hbus
    |sys b uart' Hprofile Hdevice
    |sys b uart' Hprofile Hdevice
    |sys];
    intro Hsingle; try exact Hsingle.
  - assert (Hid : hid = 0%nat).
    { destruct (decide (hid = 0%nat)) as [Heq|Hneq]; [exact Heq|].
      rewrite (Hsingle hid Hneq) in Hlookup. discriminate. }
    subst hid. intros other Hother. simpl.
    rewrite lookup_insert_ne by congruence. now apply Hsingle.
  - assert (Hid : hid = 0%nat).
    { destruct (decide (hid = 0%nat)) as [Heq|Hneq]; [exact Heq|].
      rewrite (Hsingle hid Hneq) in Hlookup. discriminate. }
    subst hid. intros other Hother. simpl.
    rewrite lookup_insert_ne by congruence.
    exact (scalar_bus_trace_preserves_single_hart _ _ _ _ _ Hbus Hsingle other Hother).
  - exact (scalar_bus_route_preserves_single_hart _ _ _ _ _ _ Hbus Hsingle).
Qed.

Theorem reachable_scalar_board_single_hart `{FloatOps} ram_size
    pc dtb initial_ram disk sectors sys :
  let board := sail_rva20s64_board_config ram_size in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (init_sys_state board pc dtb initial_ram disk sectors) sys ->
  scalar_source_single_hart sys.
Proof.
  intros board Hsteps.
  assert (Hsingle : scalar_source_single_hart (init_sys_state board pc dtb initial_ram disk sectors)).
  { intros hid Hhid. unfold board.
    change (<[0%nat := init_hart_state pc (definitions.Z_to_bv 64 0x1000) 0%nat]> (∅ : gmap nat HartState) !! hid = None).
    rewrite lookup_insert_ne by congruence. apply lookup_empty. }
  revert Hsingle.
  induction Hsteps as [before after [event Hstep]|before|before middle after _ IHleft _ IHright].
  - now apply (scalar_sys_step_preserves_single_hart _ _ _ _ Hstep).
  - exact (fun H => H).
  - intros Hsingle. now apply IHright, IHleft.
Qed.

Theorem reachable_scalar_board_hart_profile `{FloatOps} ram_size
    pc dtb initial_ram disk sectors sys h :
  let board := sail_rva20s64_board_config ram_size in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (init_sys_state board pc dtb initial_ram disk sectors) sys ->
  sys_harts sys !! 0%nat = Some h ->
  scalar_source_single_hart sys /\
  hart_scalar_paging_profile h /\
  hart_satp_mode_legal h /\
  hart_scalar_mstatus_mode_legal h /\
  hart_pmp_addresses_legal h.
Proof.
  intros board Hsteps Hhart.
  split; [exact (reachable_scalar_board_single_hart ram_size pc dtb initial_ram disk sectors sys Hsteps)|].
  split.
  - exact (reachable_system_scalar_paging_profile board pc dtb initial_ram disk sectors sys Hsteps
      0%nat h Hhart).
  - split.
    + exact (reachable_system_satp_mode_legal board pc dtb initial_ram disk sectors sys Hsteps
        0%nat h Hhart).
    + split.
      * exact (reachable_system_scalar_mstatus_mode_legal board pc dtb initial_ram disk sectors sys Hsteps
          0%nat h Hhart).
      * exact (reachable_system_pmp_addresses_legal board pc dtb initial_ram disk sectors sys Hsteps
          0%nat h Hhart).
Qed.
