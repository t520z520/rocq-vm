From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailWordOps XRegBridge PCBridge Bitfield ExecEquiv_Branch.

Import ListNotations.
Open Scope Z_scope.

(** * Execution equivalence for JAL and JALR *)

Definition sail_zicfilp_disabled :
  Sail.currentlyEnabled ST.Ext_Zicfilp = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Lemma update_elp_state_disabled (rs : reg_id) :
  Sail.update_elp_state (ST.Regidx rs) = ST.returnM tt.
Proof.
  unfold Sail.update_elp_state.
  rewrite sail_zicfilp_disabled. reflexivity.
Qed.

Lemma sail_get_next_pc_runs fallback s :
  exists tr, sail_run (with_registers fallback) (Sail.get_next_pc tt)
    s (sail_nextpc s) s tr.
Proof.
  unfold Sail.get_next_pc, ST.read_reg, Prompt_monad.read_reg,
    sail_nextpc, sail_nextpc_reg.
  eexists. econstructor; [reflexivity | constructor].
Qed.

(** The cleared JALR target.  [access_vec_dec _ 0] is zero by construction;
    the caller supplies the bit-1/extension premise via [aligned_jump]. *)
Definition sail_jalr_target (x : word64) (imm : bv 12) : word64 :=
  @update_vec_dec 64 (bv_add x (sext64 imm)) 0 (Z_to_bv 1 0).

Local Lemma extract_extract n i k s w (x : bv n) :
  (s + w <= k)%N ->
  bv_extract s w (bv_extract i k x) = bv_extract (i + s) w x.
Proof.
  intro Hsw. apply bv_eq, Z.bits_inj. intro j.
  destruct (Z_lt_ge_dec j 0) as [Hneg|Hnonneg].
  - now rewrite !Z.testbit_neg_r.
  - rewrite !bv_extract_unsigned. unfold bv_wrap, bv_modulus.
    destruct (Z_lt_ge_dec j (Z.of_N w)) as [Hj|Hj].
    + rewrite !Z.mod_pow2_bits_low by lia.
      rewrite !Z.shiftr_spec by lia.
      rewrite Z.mod_pow2_bits_low by lia.
      rewrite !Z.shiftr_spec by lia.
      f_equal. rewrite N2Z.inj_add. ring.
    + rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma update_vec_dec_bit0 (w : word64) (b : bv 1) :
  @access_vec_dec 64 (@update_vec_dec 64 w 0 b) 0 = b.
Proof.
  unfold access_vec_dec, access_mword_dec, update_vec_dec, update_mword_dec.
  unfold MachineWord.update_slice, MachineWord.slice.
  cbn.
  rewrite (extract_concat_low 63 1) by lia.
  change (bv_extract 0 1 (bv_concat (0 + 1) b (bv_extract 0 (MachineWord.Z_idx 0) w)))
    with (bv_extract 0 1 (bv_concat (1 + 0) b (bv_extract 0 (MachineWord.Z_idx 0) w))).
  rewrite (extract_concat_high 1 0).
  apply extract_all.
Qed.

Lemma update_vec_dec_bit1 (w : word64) (b : bv 1) :
  @access_vec_dec 64 (@update_vec_dec 64 w 0 b) 1 = @access_vec_dec 64 w 1.
Proof.
  unfold access_vec_dec, access_mword_dec, update_vec_dec, update_mword_dec.
  unfold MachineWord.update_slice, MachineWord.slice.
  cbn.
  rewrite (extract_concat_high 63 1 1).
  change (bv_extract 0 1 (bv_extract 1 63 w) = bv_extract 1 1 w).
  rewrite (extract_extract 64 1 63 0 1 w) by lia.
  reflexivity.
Qed.

Lemma uns_not1 :
  bv_unsigned (bv_not (Z_to_bv 64 1)) = Z.land (Z.lnot 1) (Z.ones 64).
Proof.
  rewrite bv_not_unsigned, Z_to_bv_unsigned.
  replace (bv_wrap 64 1) with 1 by (vm_compute; reflexivity).
  rewrite bv_wrap_land. reflexivity.
Qed.

Lemma land_lnot1 (a : Z) (Ha : 0 <= a < 2 ^ 64) :
  Z.land a (Z.land (Z.lnot 1) (Z.ones 64)) = 2 * (a / 2).
Proof.
  rewrite Z.land_assoc.
  assert (Hland : Z.land a (Z.lnot 1) = a - Z.land a 1).
  { symmetry. apply Z.sub_land_same_l. }
  rewrite Hland.
  assert (Hmod : Z.land a 1 = a mod 2).
  { replace 1 with (Z.ones 1) by (vm_compute; reflexivity).
    rewrite Z.land_ones by lia. change (2 ^ 1) with 2. reflexivity. }
  rewrite Hmod.
  rewrite Z.land_ones by lia.
  replace (a - a mod 2) with (2 * (a / 2)).
  2: { pose proof (Z.div_mod a 2 ltac:(lia)) as H. lia. }
  rewrite Z.mod_small.
  2: { pose proof (Z.mod_pos_bound a 2 ltac:(lia)) as Hm. lia. }
  reflexivity.
Qed.

Lemma update_unsigned (x : word64) :
  bv_unsigned (@update_vec_dec 64 x 0 (Z_to_bv 1 0)) = 2 * (bv_unsigned x / 2).
Proof.
  unfold update_vec_dec, update_mword_dec, MachineWord.update_slice, MachineWord.slice.
  cbn.
  repeat (rewrite bv_concat_unsigned at 1; [rewrite lor_shift_add | reflexivity]).
  rewrite !bv_extract_unsigned.
  change (bv_unsigned (Z_to_bv 1 0)) with 0.
  unfold bv_wrap, bv_modulus.
  replace (Z.of_N (0 + 1)) with 1 by (vm_compute; reflexivity).
  replace (Z.of_N (64 - 1 - 0)) with 63 by (vm_compute; reflexivity).
  replace (Z.of_N 0) with 0 by (vm_compute; reflexivity).
  change (2 ^ 1) with 2.
  change (2 ^ 0) with 1.
  rewrite Z.shiftr_0_r, Z.mod_1_r.
  rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 1) with 2.
  rewrite Z.mod_small with (a := bv_unsigned x / 2) (b := 2 ^ 63).
  2: { assert (Hx : 0 <= bv_unsigned x < 2 ^ 64) by apply bv_unsigned_in_range.
       split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  ring.
Qed.

Lemma jalr_target_eq (x : word64) (imm : bv 12) :
  sail_jalr_target x imm =
  bv_and (bv_add x (sext64 imm)) (bv_not (Z_to_bv 64 1)).
Proof.
  apply bv_eq.
  unfold sail_jalr_target.
  rewrite update_unsigned, bv_and_unsigned, uns_not1.
  symmetry. apply land_lnot1.
  apply bv_unsigned_in_range.
Qed.

Lemma jalr_target_aligned_intro (x : word64) (imm : bv 12) :
  @access_vec_dec 64 (bv_add x (sext64 imm)) 1 = Z_to_bv 1 0 ->
  aligned_jump (sail_jalr_target x imm).
Proof.
  intro H1. split.
  - apply update_vec_dec_bit0.
  - unfold sail_jalr_target. rewrite update_vec_dec_bit1. exact H1.
Qed.

Local Lemma execute_jal_shape (imm : bv 21) (rd : reg_id) :
  Sail.execute_JAL imm (ST.Regidx rd) =
    ST.Defs.bind (Sail.get_next_pc tt) (fun link =>
      ST.Defs.bind (Sail.get_arch_pc tt) (fun pc =>
        ST.Defs.bind (Sail.jump_to (bv_add pc (sext64 imm))) (fun r =>
          match r with
          | ST.Retire_Success tt =>
              ST.Defs.bind (Sail.wX_bits (ST.Regidx rd) link)
                (fun _ => ST.returnM Sail.RETIRE_SUCCESS)
          | failure => ST.returnM failure
          end))).
Proof. cbn [Sail.execute_JAL]. reflexivity. Qed.

Local Lemma execute_jalr_shape (imm : bv 12) (rs1 rd : reg_id) :
  Sail.execute_JALR imm (ST.Regidx rs1) (ST.Regidx rd) =
    ST.Defs.bind (Sail.get_next_pc tt) (fun link =>
      ST.Defs.bind (Sail.rX_bits (ST.Regidx rs1)) (fun x =>
        ST.Defs.bind (Sail.jump_to (sail_jalr_target x imm)) (fun r =>
          match r with
          | ST.Retire_Success tt =>
              ST.Defs.bind (Sail.update_elp_state (ST.Regidx rs1)) (fun _ =>
                ST.Defs.bind (Sail.wX_bits (ST.Regidx rd) link)
                  (fun _ => ST.returnM Sail.RETIRE_SUCCESS))
          | failure => ST.returnM failure
          end))).
Proof.
  cbn [Sail.execute_JALR]. unfold sail_jalr_target.
  reflexivity.
Qed.

Theorem execute_jal_agrees fallback h s imm rd len :
  R_pc h s ->
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  let target := bv_add (hart_pc h) (sext64 imm) in
  aligned_jump target ->
  exists s' tr,
    sail_run (with_registers fallback) (Sail.execute_JAL imm (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS s' tr /\
    R_pc h s' /\
    R_xregs (write_xreg h rd (bv_add_Z (hart_pc h) len)) s' /\
    sail_nextpc s' = target.
Proof.
  intros Hpc HR Hnext target Halign.
  rewrite execute_jal_shape.
  destruct (sail_get_next_pc_runs fallback s) as [tlink Hlink].
  destruct (sail_get_arch_pc_runs fallback s) as [tpc Hpc_run].
  assert (Halign' : aligned_jump (bv_add (sail_pc s) (sext64 imm))).
  { unfold R_pc in Hpc. rewrite <- Hpc. exact Halign. }
  destruct (sail_aligned_jump_runs fallback s
    (bv_add (sail_pc s) (sext64 imm)) Halign') as [tj Hjump].
  destruct (sail_wX_bits_runs fallback
    (put_sail_nextpc s (bv_add (sail_pc s) (sext64 imm))) rd
    (sail_nextpc s)) as [tw Hw].
  set (s1 := put_sail_nextpc s (bv_add (sail_pc s) (sext64 imm))).
  set (s2 := sail_xwrite s1 rd (sail_nextpc s)).
  exists s2, (tlink ++ (tpc ++ (tj ++ (tw ++ []))))%list.
  split.
  { eapply sail_run_bind; [exact Hlink |].
    eapply sail_run_bind; [exact Hpc_run |].
    eapply sail_run_bind; [unfold s1; exact Hjump |].
    eapply sail_run_bind; [unfold s2, s1; exact Hw |].
    constructor. }
  split.
  - unfold R_pc. unfold s2, s1.
    rewrite xwrite_preserves_sail_pc, sail_pc_put_nextpc.
    exact Hpc.
  - split.
    + rewrite <- Hnext. apply R_xregs_write.
      intro r. unfold s1.
      rewrite nextpc_write_preserves_xread. exact (HR r).
    + unfold s2, s1.
      rewrite xwrite_preserves_sail_nextpc, sail_nextpc_put_nextpc.
      unfold R_pc in Hpc. rewrite <- Hpc. reflexivity.
Qed.

Theorem execute_jalr_agrees fallback h s imm rs1 rd len :
  R_pc h s ->
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  let target := sail_jalr_target (read_xreg h rs1) imm in
  aligned_jump target ->
  exists s' tr,
    sail_run (with_registers fallback) (Sail.execute_JALR imm (ST.Regidx rs1) (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS s' tr /\
    R_pc h s' /\
    R_xregs (write_xreg h rd (bv_add_Z (hart_pc h) len)) s' /\
    sail_nextpc s' = target.
Proof.
  intros Hpc HR Hnext target Halign.
  rewrite execute_jalr_shape.
  destruct (sail_get_next_pc_runs fallback s) as [tlink Hlink].
  destruct (sail_rX_bits_runs fallback s rs1) as [trx Hrx].
  assert (Halign' : aligned_jump (sail_jalr_target (sail_xread s rs1) imm)).
  { unfold sail_jalr_target. unfold sail_jalr_target in Halign.
    rewrite <- HR. exact Halign. }
  destruct (sail_aligned_jump_runs fallback s
    (sail_jalr_target (sail_xread s rs1) imm) Halign') as [tj Hjump].
  destruct (sail_wX_bits_runs fallback
    (put_sail_nextpc s (sail_jalr_target (sail_xread s rs1) imm)) rd
    (sail_nextpc s)) as [tw Hw].
  set (s1 := put_sail_nextpc s (sail_jalr_target (sail_xread s rs1) imm)).
  set (s2 := sail_xwrite s1 rd (sail_nextpc s)).
  exists s2, (tlink ++ (trx ++ (tj ++ (tw ++ []))))%list.
  split.
  { eapply sail_run_bind with (tr1 := tlink) (tr2 := trx ++ (tj ++ (tw ++ [])));
      [exact Hlink |].
    eapply sail_run_bind with (tr1 := trx) (tr2 := tj ++ (tw ++ []));
      [exact Hrx |].
    eapply sail_run_bind with (tr1 := tj) (tr2 := tw ++ []);
      [unfold s1; exact Hjump |].
    rewrite update_elp_state_disabled.
    eapply sail_run_bind with (tr1 := []) (tr2 := tw ++ []);
      [constructor |].
    eapply sail_run_bind with (tr1 := tw) (tr2 := []);
      [unfold s2, s1; exact Hw |].
    constructor. }
  split.
  - unfold R_pc. unfold s2, s1.
    rewrite xwrite_preserves_sail_pc, sail_pc_put_nextpc.
    exact Hpc.
  - split.
    + rewrite <- Hnext. apply R_xregs_write.
      intro r. unfold s1.
      rewrite nextpc_write_preserves_xread. exact (HR r).
    + unfold s2, s1.
      rewrite xwrite_preserves_sail_nextpc, sail_nextpc_put_nextpc.
      rewrite <- (HR rs1). reflexivity.
Qed.

Lemma set_pc_write_xreg (h : HartState) (r : reg_id) (v : word64) (pc : word64) :
  set_pc (write_xreg h r v) pc = write_xreg (set_pc h pc) r v.
Proof.
  unfold set_pc, write_xreg.
  destruct (bool_decide (bv_unsigned r = 0)); reflexivity.
Qed.

Corollary jump_and_pc_commit_agree_jal fallback h s imm rd len :
  R_pc h s -> R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  let target := bv_add (hart_pc h) (sext64 imm) in
  aligned_jump target ->
  exists s' tr,
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.execute_JAL imm (ST.Regidx rd))
        (fun _ => Sail.tick_pc tt)) s tt s' tr /\
    R_pc (set_pc h target) s' /\
    R_xregs (write_xreg (set_pc h target) rd (bv_add_Z (hart_pc h) len)) s'.
Proof.
  intros Hpc HR Hnext target Halign.
  destruct (execute_jal_agrees fallback h s imm rd len Hpc HR Hnext Halign)
    as (s1 & tr1 & Hb & _ & HR1 & Hnext1).
  destruct (tick_pc_agrees fallback (write_xreg h rd (bv_add_Z (hart_pc h) len)) s1 target
    HR1 Hnext1) as (s2 & tr2 & Htick & Hpc2 & HR2).
  exists s2, (tr1 ++ tr2). split.
  - eapply sail_run_bind; eassumption.
  - split; [exact Hpc2|].
    rewrite <- set_pc_write_xreg. exact HR2.
Qed.

Corollary jump_and_pc_commit_agree_jalr fallback h s imm rs1 rd len :
  R_pc h s -> R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  let target := sail_jalr_target (read_xreg h rs1) imm in
  aligned_jump target ->
  exists s' tr,
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.execute_JALR imm (ST.Regidx rs1) (ST.Regidx rd))
        (fun _ => Sail.tick_pc tt)) s tt s' tr /\
    R_pc (set_pc h target) s' /\
    R_xregs (write_xreg (set_pc h target) rd (bv_add_Z (hart_pc h) len)) s'.
Proof.
  intros Hpc HR Hnext target Halign.
  destruct (execute_jalr_agrees fallback h s imm rs1 rd len Hpc HR Hnext Halign)
    as (s1 & tr1 & Hb & _ & HR1 & Hnext1).
  destruct (tick_pc_agrees fallback (write_xreg h rd (bv_add_Z (hart_pc h) len)) s1 target
    HR1 Hnext1) as (s2 & tr2 & Htick & Hpc2 & HR2).
  exists s2, (tr1 ++ tr2). split.
  - eapply sail_run_bind; eassumption.
  - split; [exact Hpc2|].
    rewrite <- set_pc_write_xreg. exact HR2.
Qed.

(** Variant with the literal Hart target [(x[rs1] + imm) & ~1]. *)
Theorem execute_jalr_agrees_hand fallback h s imm rs1 rd len :
  R_pc h s ->
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  let target := bv_and (bv_add (read_xreg h rs1) (sext64 imm))
    (bv_not (Z_to_bv 64 1)) in
  aligned_jump target ->
  exists s' tr,
    sail_run (with_registers fallback) (Sail.execute_JALR imm (ST.Regidx rs1) (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS s' tr /\
    R_pc h s' /\
    R_xregs (write_xreg h rd (bv_add_Z (hart_pc h) len)) s' /\
    sail_nextpc s' = target.
Proof.
  intros Hpc HR Hnext target Halign.
  assert (Heq : sail_jalr_target (read_xreg h rs1) imm = target).
  { unfold target. apply jalr_target_eq. }
  assert (Halign' : aligned_jump (sail_jalr_target (read_xreg h rs1) imm)).
  { rewrite Heq. exact Halign. }
  destruct (execute_jalr_agrees fallback h s imm rs1 rd len Hpc HR Hnext Halign')
    as (s1 & tr1 & Hb & Hpc1 & HR1 & Hnext1).
  exists s1, tr1. split; [exact Hb|]. split; [exact Hpc1|]. split; [exact HR1|].
  rewrite Hnext1. exact Heq.
Qed.

Corollary jump_and_pc_commit_agree_jalr_hand fallback h s imm rs1 rd len :
  R_pc h s -> R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  let target := bv_and (bv_add (read_xreg h rs1) (sext64 imm))
    (bv_not (Z_to_bv 64 1)) in
  aligned_jump target ->
  exists s' tr,
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.execute_JALR imm (ST.Regidx rs1) (ST.Regidx rd))
        (fun _ => Sail.tick_pc tt)) s tt s' tr /\
    R_pc (set_pc h target) s' /\
    R_xregs (write_xreg (set_pc h target) rd (bv_add_Z (hart_pc h) len)) s'.
Proof.
  intros Hpc HR Hnext target Halign.
  destruct (execute_jalr_agrees_hand fallback h s imm rs1 rd len Hpc HR Hnext Halign)
    as (s1 & tr1 & Hb & _ & HR1 & Hnext1).
  destruct (tick_pc_agrees fallback (write_xreg h rd (bv_add_Z (hart_pc h) len)) s1 target
    HR1 Hnext1) as (s2 & tr2 & Htick & Hpc2 & HR2).
  exists s2, (tr1 ++ tr2). split.
  - eapply sail_run_bind; eassumption.
  - split; [exact Hpc2|].
    rewrite <- set_pc_write_xreg. exact HR2.
Qed.
