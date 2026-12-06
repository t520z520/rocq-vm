(** * The generated LR reservation write and its architectural frame *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  LrScEquiv PCBridge XRegBridge ClockBridge FenceEquiv PmpEquiv MachineRegisterEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Definition scalar_sail_set_reservation (s : ST.regstate) (addr : option paddr) : ST.regstate :=
  ST.register_set sail_reservation_addr_reg addr s.

Lemma scalar_sail_reservation_lookup_other q s addr :
  q <> sail_reservation_addr_reg ->
  ST.register_lookup q (scalar_sail_set_reservation s addr) = ST.register_lookup q s.
Proof.
  intro Hneq. unfold scalar_sail_set_reservation.
  apply register_lookup_set_other. now apply register_beq_false_of_neq.
Qed.

Lemma scalar_R_hart_set_reservation h s addr :
  R_hart h s -> R_hart (set_reservation h addr) (scalar_sail_set_reservation s addr).
Proof.
  intros [Hpc Hx Hpriv Hmc Hsc Hme Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  assert (Hframe := fun q Hneq => scalar_sail_reservation_lookup_other q s addr Hneq).
  constructor.
  - unfold R_pc, sail_pc in *. rewrite Hframe by discriminate. exact Hpc.
  - unfold R_xregs in *. intro r.
    change (read_xreg (set_reservation h addr) r) with (read_xreg h r).
    rewrite Hx. unfold sail_xread.
    destruct (sail_xreg r) as [x|]; [|reflexivity].
    symmetry. exact (Hframe (ST.R_bitvector_64 x) ltac:(discriminate)).
  - unfold R_privilege in *. rewrite Hframe by discriminate. exact Hpriv.
  - destruct Hmc. constructor; rewrite Hframe by discriminate; assumption.
  - destruct Hsc. constructor; rewrite Hframe by discriminate; assumption.
  - destruct Hme. constructor; rewrite Hframe by discriminate; assumption.
  - destruct Hcnt. constructor; rewrite Hframe by discriminate; assumption.
  - unfold R_counter_inhibit in *. rewrite Hframe by discriminate. exact Hci.
  - intro r. unfold R_fregs, sail_fread in *.
    change (hart_fregs (set_reservation h addr) r) with (hart_fregs h r).
    rewrite Hfr.
    symmetry. exact (Hframe (ST.R_bitvector_64 (sail_freg r)) ltac:(discriminate)).
  - unfold R_fcsr in *. rewrite Hframe by discriminate. exact Hfcsr.
  - destruct Hpmp as [Hcfg Haddr]. constructor; intro i.
    + unfold sail_pmpcfg_at in *. rewrite Hframe by discriminate. exact (Hcfg i).
    + unfold sail_pmpaddr_at in *. rewrite Hframe by discriminate. exact (Haddr i).
  - unfold R_wait in *. unfold sail_hart_state. rewrite Hframe by discriminate. exact Hwait.
  - destruct Hb. constructor; [assumption | ..]; rewrite Hframe by discriminate; assumption.
Qed.

Theorem sail_aligned_lr_installs_related_reservation h s pa aw :
  R_hart h s ->
  paddr_valid pa = true ->
  is_aligned pa (atomic_width_to_access aw) = true ->
  exists trace,
    sail_run (with_registers reject_effects)
      (Sail.load_reservation pa (width_bytes_Z (atomic_width_to_access aw)))
      s tt (scalar_sail_set_reservation s (Some pa)) trace /\
    R_hart (set_reservation h (Some pa)) (scalar_sail_set_reservation s (Some pa)) /\
    R_sail_reservation (hart_reservation (set_reservation h (Some pa)))
      (scalar_sail_set_reservation s (Some pa)).
Proof.
  intros Hrelated Hvalid Haligned.
  pose proof (aligned_lr_fits_reservation_granule pa aw Hvalid Haligned) as Hfits.
  cbn zeta in Hfits.
  eexists. split.
  - unfold Sail.load_reservation, scalar_sail_set_reservation.
    cbv beta zeta delta [Sail.plat_reservation_set_size_exp].
    rewrite Hfits. cbn. econstructor; [reflexivity | constructor].
  - split; [now apply scalar_R_hart_set_reservation |].
    unfold R_sail_reservation, scalar_sail_set_reservation.
    apply register_lookup_set_same.
Qed.
