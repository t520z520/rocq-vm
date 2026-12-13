(** * Reachable source environment configuration disables S/U pointer masking *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import base decidable gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BoardHartInvariant MisaPreservation IrqEquivSelect
  SailBridge HartStateEquiv ScalarAccessPointerMask.

Open Scope Z_scope.

Definition csr_envcfg_pmm_clear (cs : CsrState) : Prop :=
  bv_extract 32 2 (csr_menvcfg cs) = Z_to_bv 2 0 /\
  bv_extract 32 2 (csr_senvcfg cs) = Z_to_bv 2 0.

Definition hart_envcfg_pmm_clear (h : HartState) : Prop :=
  csr_envcfg_pmm_clear (hart_csr h).

Local Lemma envcfg_pmm_extract_eq (a b : word64) :
  bv_bit a 32 = bv_bit b 32 -> bv_bit a 33 = bv_bit b 33 ->
  bv_extract 32 2 a = bv_extract 32 2 b.
Proof.
  unfold bv_bit. intros H32 H33.
  apply bv_eq, Z.bits_inj_iff'; intros i Hi.
  rewrite !bv_extract_unsigned.
  unfold bv_wrap, bv_modulus. change (Z.of_N 2) with 2.
  rewrite !Z.testbit_mod_pow2 by lia.
  destruct (Z.ltb_spec i 2) as [Hlow | Hhigh]; [|reflexivity].
  rewrite !Z.shiftr_spec by lia.
  assert (i = 0 \/ i = 1) by lia.
  now destruct H as [-> | ->].
Qed.

Local Lemma envcfg_pmm_and_clear (value mask : word64) :
  bv_bit mask 32 = false -> bv_bit mask 33 = false ->
  bv_extract 32 2 (bv_and value mask) = Z_to_bv 2 0.
Proof.
  intros H32 H33.
  change (bv_extract 32 2 (bv_and value mask) = bv_extract 32 2 (Z_to_bv 64 0)).
  apply envcfg_pmm_extract_eq; rewrite bv_bit_and_64 by lia;
    now rewrite ?H32, ?H33, andb_false_r.
Qed.

Local Ltac solve_envcfg_pmm_csr_write Hwrite Hclear :=
  lazymatch type of Hwrite with
  | Some _ = Some _ =>
      injection Hwrite as <-; destruct Hclear as [Hm Hs]; split;
      cbn [dirty_fs csr_menvcfg csr_senvcfg];
      first [exact Hm | exact Hs | apply envcfg_pmm_and_clear; reflexivity]
  | None = Some _ => discriminate Hwrite
  | (if ?cond then _ else _) = Some _ =>
      destruct cond; cbn beta iota zeta in Hwrite; solve_envcfg_pmm_csr_write Hwrite Hclear
  | _ =>
      match goal with p : positive |- _ =>
        destruct p; cbn beta iota zeta in Hwrite; solve_envcfg_pmm_csr_write Hwrite Hclear
      end
  end.

Lemma csr_write_preserves_envcfg_pmm_clear cs priv addr value cs' :
  csr_write cs priv addr value = Some cs' ->
  csr_envcfg_pmm_clear cs -> csr_envcfg_pmm_clear cs'.
Proof.
  intros Hwrite Hclear. unfold csr_write in Hwrite.
  destruct (csr_is_readonly addr || negb (priv_le (csr_min_priv addr) priv))%bool;
    try discriminate Hwrite.
  unfold csr_envcfg_pmm_clear in *.
  destruct (bv_unsigned addr) as [|p|p]; cbn beta iota zeta in Hwrite;
    solve_envcfg_pmm_csr_write Hwrite Hclear.
Qed.

Local Lemma envcfg_pmm_trap h irq code value :
  hart_envcfg_pmm_clear h -> hart_envcfg_pmm_clear (apply_trap h irq code value).
Proof.
  unfold hart_envcfg_pmm_clear, csr_envcfg_pmm_clear, apply_trap, take_trap.
  cbn beta zeta. intros Hclear. destruct (_ && _); exact Hclear.
Qed.

Local Lemma envcfg_pmm_waiting irqs mtime h :
  hart_envcfg_pmm_clear h -> hart_envcfg_pmm_clear (step_waiting_wfi irqs mtime h).
Proof.
  intro Hclear. unfold step_waiting_wfi.
  destruct (bool_decide _), (irq_exit_wfi irqs), (wfi_tw_fault h);
    first [exact Hclear | now apply envcfg_pmm_trap].
Qed.

Local Lemma envcfg_pmm_bump cycle retired cs :
  csr_envcfg_pmm_clear (bump_counters_with cycle retired cs) <-> csr_envcfg_pmm_clear cs.
Proof. reflexivity. Qed.

Local Lemma envcfg_pmm_retire retired cs :
  csr_envcfg_pmm_clear (bump_counters retired cs) <-> csr_envcfg_pmm_clear cs.
Proof. reflexivity. Qed.

Local Lemma envcfg_pmm_accrue cs flags :
  csr_envcfg_pmm_clear (accrue_fflags cs flags) <-> csr_envcfg_pmm_clear cs.
Proof. unfold accrue_fflags. destruct (bool_decide _); reflexivity. Qed.

Local Lemma envcfg_pmm_dirty cs :
  csr_envcfg_pmm_clear (dirty_fs cs) <-> csr_envcfg_pmm_clear cs.
Proof. reflexivity. Qed.

Local Lemma envcfg_pmm_latch addr mtime before after :
  csr_envcfg_pmm_clear (csr_latch_stip_on_stce_disable addr mtime before after) <->
  csr_envcfg_pmm_clear after.
Proof. unfold csr_latch_stip_on_stce_disable. destruct (_ && _); reflexivity. Qed.

Lemma hart_step_using_preserves_envcfg_pmm_clear `{FloatOps}
    translate E (emit : HartOutcome -> HartEvent -> E) cfg irqs mtime h event h' :
  hart_step_using translate E emit cfg irqs mtime h event h' ->
  hart_envcfg_pmm_clear h -> hart_envcfg_pmm_clear h'.
Proof.
  intro Hstep. destruct Hstep; intro Hclear; try exact Hclear;
    try solve [now apply envcfg_pmm_trap]; try solve [now apply envcfg_pmm_waiting].
  all: try solve [unfold enter_wfi; destruct (cfg_wfi_is_nop cfg); exact Hclear].
  all: try solve [unfold exec_mret, exec_sret; cbn beta zeta; exact Hclear].
  all: unfold hart_envcfg_pmm_clear in *; try unfold h2 in *; try unfold h1 in *.
  all: cbn [retire_to retire_csr_to set_pc set_csr set_tlb set_icache set_sbuf
    set_reservation set_wait write_freg bump_counters hart_csr];
    repeat rewrite MisaPreservation.write_xreg_preserves_csr;
    cbn [set_csr hart_csr]; rewrite ?envcfg_pmm_bump, ?envcfg_pmm_accrue, ?envcfg_pmm_dirty;
    try exact Hclear.
  all: try solve [match goal with
  | Hwrite : (if ?do_write then csr_write _ _ _ _ = Some _ else _) |- _ =>
      try unfold after; destruct do_write; cbn beta iota zeta in *;
      rewrite ?envcfg_pmm_bump, ?envcfg_pmm_latch;
      first [eapply csr_write_preserves_envcfg_pmm_clear; eassumption | now rewrite Hwrite]
  end].
  all: now rewrite envcfg_pmm_retire, envcfg_pmm_accrue, ?envcfg_pmm_dirty.
Qed.

Theorem reachable_board_hart_envcfg_pmm_clear `{FloatOps} board pc dtb ram disk sectors sys :
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  board_harts_satisfy hart_envcfg_pmm_clear (sys_harts sys).
Proof.
  apply reachable_board_harts_satisfy.
  - intros h rsrv Hclear. exact Hclear.
  - intros hid before h event h' Hstep Hclear. unfold board_hart_step in Hstep.
    destruct (vb_sail_profile board).
    + exact (hart_step_using_preserves_envcfg_pmm_clear translate_addr_direct HartEvent
        (fun _ ev => ev) _ _ _ _ _ _ Hstep Hclear).
    + exact (hart_step_using_preserves_envcfg_pmm_clear translate_addr HartEvent
        (fun _ ev => ev) _ _ _ _ _ _ Hstep Hclear).
  - intro hid. split; reflexivity.
Qed.

Theorem sail_envcfg_pmm_disabled_from_hart h s :
  R_hart h s -> hart_envcfg_pmm_clear h ->
  scalar_pmm_disabled s PrivS /\ scalar_pmm_disabled s PrivU.
Proof.
  intros Hhart [Hm Hs]. split; cbn [scalar_pmm_disabled].
  - rewrite (R_hart_menvcfg h s Hhart).
    unfold Sail._get_MEnvcfg_PMM, subrange_vec_dec.
    rewrite !autocast_refl. unfold to_word_idx. rewrite !MachineWord.cast_idx_refl.
    exact Hm.
  - rewrite (R_hart_senvcfg h s Hhart).
    unfold Sail._get_SEnvcfg_PMM, subrange_vec_dec.
    rewrite !autocast_refl. unfold to_word_idx. rewrite !MachineWord.cast_idx_refl.
    exact Hs.
Qed.
