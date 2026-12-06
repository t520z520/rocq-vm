(** * Clock-filter invariant and an obstruction at unrestricted board boundaries *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge PCBridge
  XRegBridge HartStateEquiv MachineRegisterEquiv ActualResetRHart ScalarAccessActualResetCache
  SailBoardInputs ClintEquiv_Profile SigEquiv
  ScalarAccessBoardBoundary ScalarAccessBoardInitialBare ScalarAccessBoardControls ScalarAccessBoardTranslationProfile
  ScalarAccessBoardCachePostlude ScalarAccessBoardSoftwareMip ScalarAccessUpdateMip
  IrqEquivSourceMipBridge.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Definition scalar_board_clock_filters_clear (s : ST.regstate) : Prop :=
  ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s = Z_to_bv 64 0 /\
  ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s = Z_to_bv 64 0.

Theorem scalar_board_reset_clock_filters_clear :
  scalar_board_clock_filters_clear ActualResetRHart.actual_reset_final.
Proof. exact scalar_actual_reset_clock_filters_clear. Qed.

Theorem scalar_board_clock_filters_preserved s s' :
  scalar_board_controls_preserved s s' ->
  scalar_board_clock_filters_clear s ->
  scalar_board_clock_filters_clear s'.
Proof.
  intros Hframe [Hcycle Hretire].
  split; rewrite Hframe by (unfold scalar_board_control_registers; simpl; tauto);
    assumption.
Qed.

Lemma scalar_board_zero_counter_filter priv :
  Sail.counter_priv_filter_bit (Z_to_bv 64 0) priv = ('b"0").
Proof. destruct priv; apply bv_eq; vm_compute; reflexivity. Qed.

Theorem scalar_board_clock_filter_bits_clear s priv :
  scalar_board_clock_filters_clear s ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    priv = ('b"0") /\
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s)
    priv = ('b"0").
Proof.
  intros [Hcycle Hretire]. rewrite Hcycle, Hretire.
  split; apply scalar_board_zero_counter_filter.
Qed.

Theorem scalar_board_clock_filters_agree cs s priv :
  scalar_board_clock_filters_clear s ->
  R_counter_inhibit cs s ->
  clock_gate s priv = negb (bv_bit (csr_mcountinhibit cs) 0) /\
  retire_gate s priv = negb (bv_bit (csr_mcountinhibit cs) 2).
Proof.
  intros Hclear Hinh.
  destruct (scalar_board_clock_filter_bits_clear s priv Hclear) as [Hcycle Hretire].
  split; [now apply clock_gate_agrees | now apply retire_gate_agrees].
Qed.

Definition R_scalar_board_clock_boundary sys h s : Prop :=
  R_scalar_board_boundary sys h s /\ scalar_board_clock_filters_clear s.

Theorem scalar_board_clock_boundary_extend sys h s sys' h' s' :
  R_scalar_board_clock_boundary sys h s ->
  R_scalar_board_boundary sys' h' s' ->
  scalar_board_controls_preserved s s' ->
  R_scalar_board_clock_boundary sys' h' s'.
Proof.
  intros [_ Hclear] Hboundary Hframe. split; [exact Hboundary |].
  now apply (scalar_board_clock_filters_preserved s s').
Qed.

(** The generated machine-mode filter is the MINH bit of mcyclecfg.
    The architectural relation and current board boundary omit that register. *)
Definition scalar_board_set_machine_cycle_filter (s : ST.regstate) : ST.regstate :=
  ST.register_set (ST.R_bitvector_64 ST.mcyclecfg) (Z_to_bv 64 (2 ^ 62)) s.

Local Lemma scalar_board_cycle_filter_other s r :
  ST.register_beq r (ST.R_bitvector_64 ST.mcyclecfg) = false ->
  ST.register_lookup r (scalar_board_set_machine_cycle_filter s) = ST.register_lookup r s.
Proof. unfold scalar_board_set_machine_cycle_filter. apply register_lookup_set_other. Qed.

Local Ltac scalar_clock_frame :=
  rewrite scalar_board_cycle_filter_other by
    (cbn [ST.register_beq ST.num_of_register_bitvector_64]; reflexivity).

Lemma scalar_board_cycle_filter_preserves_hart h s :
  R_hart h s -> R_hart h (scalar_board_set_machine_cycle_filter s).
Proof.
  intros [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hci Hfr Hfcsr Hpmp Hwait Hboundary].
  constructor.
  - unfold R_pc, sail_pc in *. scalar_clock_frame. exact Hpc.
  - intro r. rewrite Hx. unfold sail_xread.
    destruct (sail_xreg r) as [x |] eqn:Hxreg; [|reflexivity].
    symmetry. apply (scalar_board_cycle_filter_other s (ST.R_bitvector_64 x)).
    change (Z.eqb (ST.num_of_register_bitvector_64 x) 128 = false).
    apply Z.eqb_neq. pose proof (sail_xreg_ordinal_range r x Hxreg). lia.
  - unfold R_privilege in *. scalar_clock_frame. exact Hpriv.
  - destruct Hmc. constructor; scalar_clock_frame; assumption.
  - destruct Hsc. constructor; scalar_clock_frame; assumption.
  - destruct Hextra. constructor; scalar_clock_frame; assumption.
  - destruct Hcnt. constructor; scalar_clock_frame; assumption.
  - unfold R_counter_inhibit in *. scalar_clock_frame. exact Hci.
  - intro r. rewrite Hfr. unfold sail_fread.
    symmetry. apply (scalar_board_cycle_filter_other s (ST.R_bitvector_64 (sail_freg r))).
    change (Z.eqb (ST.num_of_register_bitvector_64 (sail_freg r)) 128 = false).
    apply Z.eqb_neq. pose proof (sail_freg_num_range r). lia.
  - unfold R_fcsr in *. scalar_clock_frame. exact Hfcsr.
  - destruct Hpmp. constructor; intro i; unfold sail_pmpcfg_at, sail_pmpaddr_at in *;
      scalar_clock_frame; auto.
  - unfold R_wait, sail_hart_state in *. scalar_clock_frame. exact Hwait.
  - destruct Hboundary. constructor; try scalar_clock_frame; assumption.
Qed.

Theorem scalar_board_cycle_filter_preserves_boundary sys h s :
  R_scalar_board_boundary sys h s ->
  R_scalar_board_boundary sys h (scalar_board_set_machine_cycle_filter s).
Proof.
  intros [Hsingle Hhart0 Hbuffer Hhart Hdevices Hcache Hcontrols Hmip].
  constructor; try assumption.
  - now apply scalar_board_cycle_filter_preserves_hart.
  - destruct Hdevices as [[Hmsip Hcmp Htime] Hsig].
    constructor.
    + constructor; scalar_clock_frame; assumption.
    + unfold R_sail_sig in *. repeat rewrite scalar_board_cycle_filter_other by reflexivity.
      exact Hsig.
  - apply (scalar_direct_cache_lookup_frame (hart_tlb h) s); [|exact Hcache].
    apply scalar_board_cycle_filter_other. reflexivity.
  - destruct Hcontrols. constructor; scalar_clock_frame; assumption.
  - eapply (scalar_software_mip_frame_congr (hart_csr h) (hart_csr h) s).
    + reflexivity.
    + reflexivity.
    + unfold sail_mip_raw. apply (scalar_board_cycle_filter_other s SailIrqUpdate.r_mip). reflexivity.
    + exact Hmip.
Qed.

Local Lemma scalar_board_add_one_changes_word (w : word64) :
  bv_add_Z w 1 <> w.
Proof.
  intro H. apply (f_equal bv_unsigned) in H.
  rewrite bv_add_Z_unsigned in H.
  change ((bv_unsigned w + 1) mod 18446744073709551616 = bv_unsigned w) in H.
  pose proof (Z.div_mod (bv_unsigned w + 1) 18446744073709551616 ltac:(discriminate)) as Hdiv.
  rewrite H in Hdiv. lia.
Qed.

(** The generated clock can leave mcycle unchanged at a related boundary
    where the source advances it. The source and Sail starting counters
    are equal, and the same Sail tick still advances mtime. *)
Theorem scalar_board_cycle_filter_obstruction sys h s :
  R_scalar_board_boundary sys h s ->
  hart_priv h = PrivM ->
  bv_bit (csr_mcountinhibit (hart_csr h)) 0 = false ->
  let altered := scalar_board_set_machine_cycle_filter s in
  R_scalar_board_boundary sys h altered /\
  exists trace,
    sail_run (with_registers reject_effects) (Sail.tick_clock tt)
      altered tt (tick_clock_state altered) trace /\
    ~ R_counters (bump_counters false (hart_csr h)) (tick_clock_state altered).
Proof.
  intros Hboundary Hmachine Hcy altered.
  pose proof (scalar_board_cycle_filter_preserves_boundary _ _ _ Hboundary) as Haltered.
  split; [exact Haltered |].
  destruct (sail_tick_clock_exact reject_effects altered) as [trace Hclock].
  exists trace. split; [exact Hclock |].
  pose proof (scalar_boundary_hart_related _ _ _ Haltered) as Hhart.
  assert (Hpriv : ST.register_lookup sail_priv_reg altered = ST.Machine).
  { pose proof (rh_privilege _ _ Hhart) as Hpriv.
    unfold R_privilege in Hpriv. now rewrite Hmachine in Hpriv. }
  assert (Hgate : clock_gate altered ST.Machine = false).
  { unfold clock_gate, altered, scalar_board_set_machine_cycle_filter.
    rewrite register_lookup_set_same.
    replace (@eq_vec 1 (Sail.counter_priv_filter_bit (Z_to_bv 64 (2 ^ 62)) ST.Machine)
      ('b"0")) with false by reflexivity.
    apply andb_false_r. }
  destruct (rh_counters _ _ Hhart) as [Hvalue _].
  change (csr_mcycle (hart_csr h) = ST.register_lookup sail_mcycle_reg altered) in Hvalue.
  intros [Hafter _]. rewrite tick_clock_mcycle, Hpriv, Hgate, <- Hvalue in Hafter.
  unfold bump_counters, bump_counters_with in Hafter.
  rewrite Hcy in Hafter. cbn [set_counters csr_mcycle] in Hafter.
  exact (scalar_board_add_one_changes_word _ Hafter).
Qed.

Lemma scalar_board_clock_filter_csrs_disabled priv access :
  Sail.is_CSR_accessible (Z_to_bv 12 0x321) priv access = ST.returnM false /\
  Sail.is_CSR_accessible (Z_to_bv 12 0x322) priv access = ST.returnM false.
Proof. split; reflexivity. Qed.

Theorem scalar_board_clock_boundary_from_reset ram_size ram disk sectors :
  4 <= ram_size <= 0x80000000 ->
  R_scalar_board_clock_boundary (scalar_board_reset_sys ram_size ram disk sectors)
    scalar_board_reset_hart (scalar_board_reset_sail_state ram_size).
Proof.
  intro Hsize. split.
  - exact (proj1 (scalar_board_reset_starts_at_bare_boundary ram_size ram disk sectors Hsize)).
  - exact (scalar_board_reset_filter_registers_clear ram_size).
Qed.

(** A concrete family of counterexamples to clock agreement from only the
    existing board relation, using the related source reset hart. *)
Theorem scalar_board_reset_relation_admits_filtered_clock ram_size ram disk sectors :
  4 <= ram_size <= 0x80000000 ->
  let sys := scalar_board_reset_sys ram_size ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_board_reset_sail_state ram_size in
  let altered := scalar_board_set_machine_cycle_filter s in
  exists trace,
    R_scalar_board_boundary sys h altered /\
    sail_run (with_registers reject_effects) (Sail.tick_clock tt)
      altered tt (tick_clock_state altered) trace /\
    ~ R_counters (bump_counters false (hart_csr h)) (tick_clock_state altered).
Proof.
  intros Hsize sys h s altered.
  pose proof (proj1 (scalar_board_clock_boundary_from_reset ram_size ram disk sectors Hsize))
    as Hboundary.
  destruct (scalar_board_cycle_filter_obstruction sys h s Hboundary eq_refl eq_refl)
    as (Haltered & trace & Htick & Hcounter).
  exists trace. split; [exact Haltered | now split].
Qed.
