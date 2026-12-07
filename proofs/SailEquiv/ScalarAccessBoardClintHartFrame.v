(** * Device register frames preserve the architectural hart state *)
From Stdlib Require Import ZArith Lia.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge
  HartStateEquiv XRegBridge PCBridge SailIrqUpdate MachineRegisterEquiv ClockBridge.

Open Scope Z_scope.

Local Ltac solve_clint_register :=
  unfold r_mtime, r_mtimecmp, r_msip;
  let Heq := fresh "Heq" in
  intro Heq; try discriminate Heq;
  let Hordinal_equal := fresh "Hordinal_equal" in
  injection Heq as Hordinal_equal;
  try (apply (f_equal ST.num_of_register_bitvector_64) in Hordinal_equal);
  cbn [ST.num_of_register_bitvector_64] in *; lia.

Lemma R_hart_frame_clint h s s' :
  R_hart h s ->
  (forall q, q <> r_mtime -> q <> r_mtimecmp -> q <> r_msip -> ST.register_lookup q s' = ST.register_lookup q s) ->
  R_hart h s'.
Proof.
  intros Hh Hframe.
  destruct Hh as [Hpc Hx Hpriv Hmc Hsc Hme Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  constructor.
  - unfold R_pc in *. unfold sail_pc in *.
    rewrite Hpc. symmetry.
    exact (Hframe sail_pc_reg ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)).
  - unfold R_xregs in *. intro r. rewrite Hx. unfold sail_xread.
    destruct (sail_xreg r) as [x|] eqn:Hxr; [|reflexivity].
    symmetry.
    pose proof (sail_xreg_ordinal_range r x Hxr) as Hordinal.
    refine (Hframe (ST.R_bitvector_64 x) _ _ _); solve_clint_register.
  - unfold R_privilege in *. rewrite Hframe by discriminate. exact Hpriv.
  - destruct Hmc as [Hmisa Hms Hmie Hmideleg Hmedeleg Hmtvec Hmepc Hmcause Hmtval].
    constructor; try (rewrite Hframe by discriminate); assumption.
  - destruct Hsc as [Hstvec Hsscratch Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg Hstimecmp].
    constructor; try (rewrite Hframe by discriminate); assumption.
  - destruct Hme as [Hmscratch Hmcounteren Hmcountinhibit Hmenvcfg].
    constructor; try (rewrite Hframe by discriminate); assumption.
  - destruct Hcnt as [Hcy Hir]. constructor;
      rewrite Hframe by discriminate; assumption.
  - unfold R_counter_inhibit in *. rewrite Hframe by discriminate. exact Hci.
  - intro r. unfold R_fregs in *. unfold sail_fread in *.
    rewrite Hfr. symmetry.
    pose proof (sail_freg_num_range r) as Hordinal.
    refine (Hframe (ST.R_bitvector_64 (sail_freg r)) _ _ _); solve_clint_register.
  - unfold R_fcsr in *. rewrite Hframe by discriminate. exact Hfcsr.
  - destruct Hpmp as [Hcfg Haddr]. constructor; intro i.
    + unfold sail_pmpcfg_at in *. rewrite Hframe by discriminate. exact (Hcfg i).
    + unfold sail_pmpaddr_at in *. rewrite Hframe by discriminate. exact (Haddr i).
  - unfold R_wait in *. unfold sail_hart_state.
    rewrite Hframe by discriminate. exact Hwait.
  - destruct Hb as [Hsb Htrig Hev Help]. constructor.
    + exact Hsb.
    + rewrite Hframe by discriminate. exact Htrig.
    + rewrite Hframe by discriminate. exact Hev.
    + rewrite Hframe by discriminate. exact Help.
Qed.
