(** * Plain read/write CSR equivalence: [mscratch] only

    This is the narrow, fast counterpart of the mscratch part of
    [CsrEquiv_General.v].  It covers machine-mode accesses to CSR [0x340]
    only, and factors every [doCSR] run through [check_CSR], [read_CSR],
    [write_CSR], [rX_bits] and [wX_bits] with [sail_run_bind]. *)

From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailWordOps XRegBridge ClockBridge SailPostlude
  HartStateEquiv.

Import ListNotations.
Open Scope Z_scope.

Local Instance csr_regidx_eq_dec : EqDecision ST.regidx := ST.Decidable_eq_regidx.
Local Instance csr_access_eq_dec : EqDecision ST.CSRAccessType :=
  ST.Decidable_eq_CSRAccessType.

Definition plain_mscratch_addr : mword 12 := Z_to_bv 12 0x340.
Definition plain_mscratch_reg : ST.register := ST.R_bitvector_64 ST.mscratch.

Lemma bind_returnM_m {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.

(** ** [read_CSR] on mscratch *)

Theorem sail_read_mscratch_exact fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR plain_mscratch_addr) s
    (ST.register_lookup plain_mscratch_reg s) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg plain_mscratch_reg)
      (fun v => ST.returnM v)) s
      (ST.register_lookup plain_mscratch_reg s) s tr).
  destruct (sail_read_reg_runs fallback s plain_mscratch_reg) as [tr H].
  exists (tr ++ []). eapply sail_run_bind; [exact H |]. constructor.
Qed.

Lemma csr_read_mscratch_machine cfg cs irqs mtime :
  csr_read cfg cs PrivM irqs mtime plain_mscratch_addr = Some (csr_mscratch cs).
Proof. vm_compute. reflexivity. Qed.

Theorem sail_read_mscratch_agrees cfg cs irqs mtime s :
  R_machine_extra_csrs cs s ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR plain_mscratch_addr) s
    (csr_mscratch cs) s tr /\
  csr_read cfg cs PrivM irqs mtime plain_mscratch_addr = Some (csr_mscratch cs).
Proof.
  intro Hrel. pose proof (R_me_mscratch _ _ Hrel) as Hms.
  destruct (sail_read_mscratch_exact reject_effects s) as [tr Hrun].
  exists tr. split; [|apply csr_read_mscratch_machine].
  unfold plain_mscratch_reg in Hrun. now rewrite Hms in Hrun.
Qed.

(** ** [write_CSR] on mscratch *)

Lemma eq_vec_mscratch_344 :
  @eq_vec 12 plain_mscratch_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12)
       (HexString.Raw.to_N "344" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma eq_vec_mscratch_144 :
  @eq_vec 12 plain_mscratch_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12)
       (HexString.Raw.to_N "144" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma generic_neq_csrwrite_self :
  @Instances.generic_neq ST.CSRAccessType ST.CSRWrite ST.CSRWrite
    ST.Decidable_eq_CSRAccessType = false.
Proof. vm_compute. reflexivity. Qed.

Lemma generic_eq_csrwrite_csrread :
  @Instances.generic_eq ST.CSRAccessType ST.CSRWrite ST.CSRRead
    ST.Decidable_eq_CSRAccessType = false.
Proof. vm_compute. reflexivity. Qed.

Lemma ext_check_CSR_true (csr : mword 12) (p : ST.Privilege)
    (access : ST.CSRAccessType) :
  Sail.ext_check_CSR csr p access = true.
Proof. reflexivity. Qed.

Lemma sail_not_true : ST.not true = false.
Proof. reflexivity. Qed.

Lemma check_CSR_result_mscratch_machine_read :
  Sail.check_CSR_result plain_mscratch_addr ST.Machine ST.CSRRead =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_result_mscratch_machine_write :
  Sail.check_CSR_result plain_mscratch_addr ST.Machine ST.CSRWrite =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_result_mscratch_machine_rw :
  Sail.check_CSR_result plain_mscratch_addr ST.Machine ST.CSRReadWrite =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Definition write_mscratch_state (s : ST.regstate) (v : word64) : ST.regstate :=
  ST.register_set plain_mscratch_reg v s.

Definition csr_write_val (op : ST.csrop) (old src : word64) : word64 :=
  match op with
  | ST.CSRRW => src
  | ST.CSRRS => @or_vec 64 old src
  | ST.CSRRC => @and_vec 64 old (@not_vec 64 src)
  end.

Theorem sail_write_mscratch_exact fallback s (v : word64) :
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR plain_mscratch_addr v) s
    (@Values.Ok word64 unit v) (write_mscratch_state s v) tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.write_reg plain_mscratch_reg v)
      (fun _ => ST.Defs.bind (ST.Defs.read_reg plain_mscratch_reg)
        (fun w => ST.returnM (@Values.Ok word64 unit w))))
    s (@Values.Ok word64 unit v) (write_mscratch_state s v) tr).
  unfold write_mscratch_state.
  eexists. econstructor; [reflexivity |].
  cbn beta. econstructor; [|constructor].
  change (Some (ST.register_lookup plain_mscratch_reg
      (ST.register_set plain_mscratch_reg v s),
    ST.register_set plain_mscratch_reg v s) =
    Some (v, ST.register_set plain_mscratch_reg v s)).
  now rewrite register_lookup_set_same.
Qed.

Lemma csr_write_mscratch_value cs cs' v :
  csr_write cs PrivM plain_mscratch_addr v = Some cs' ->
  csr_mscratch cs' = v.
Proof.
  intro H. inversion H. reflexivity.
Qed.

Lemma csr_write_mscratch_preserves_mcounteren cs cs' v :
  csr_write cs PrivM plain_mscratch_addr v = Some cs' ->
  csr_mcounteren cs' = csr_mcounteren cs.
Proof.
  intro H. inversion H. reflexivity.
Qed.

Lemma csr_write_mscratch_preserves_mcountinhibit cs cs' v :
  csr_write cs PrivM plain_mscratch_addr v = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit cs.
Proof.
  intro H. inversion H. reflexivity.
Qed.

Lemma csr_write_mscratch_preserves_menvcfg cs cs' v :
  csr_write cs PrivM plain_mscratch_addr v = Some cs' ->
  csr_menvcfg cs' = csr_menvcfg cs.
Proof.
  intro H. inversion H. reflexivity.
Qed.

(** Register number facts used to keep [mscratch] and the GPRs apart. *)

Lemma mscratch_num_eq :
  ST.num_of_register_bitvector_64 ST.mscratch = 56.
Proof. reflexivity. Qed.

Lemma menvcfg_num_eq :
  ST.num_of_register_bitvector_64 ST.menvcfg = 14.
Proof. reflexivity. Qed.

Lemma register_bitvector_64_beq_false (a b : ST.register_bitvector_64) :
  ST.num_of_register_bitvector_64 a <>
    ST.num_of_register_bitvector_64 b ->
  ST.register_beq (ST.R_bitvector_64 a) (ST.R_bitvector_64 b) = false.
Proof.
  intro H. unfold ST.register_beq, ST.register_bitvector_64_beq.
  now apply Z.eqb_neq.
Qed.

Lemma R_machine_extra_csrs_mscratch_write cs cs' s v :
  R_machine_extra_csrs cs s ->
  csr_write cs PrivM plain_mscratch_addr v = Some cs' ->
  R_machine_extra_csrs cs' (write_mscratch_state s v).
Proof.
  intros H Hwrite.
  destruct H as [Hms Hmc Hmi Hme].
  split.
  - unfold write_mscratch_state. rewrite register_lookup_set_same.
    now rewrite (csr_write_mscratch_value cs cs' v Hwrite).
  - unfold write_mscratch_state.
    rewrite register_lookup_set_other by reflexivity.
    rewrite (csr_write_mscratch_preserves_mcounteren cs cs' v Hwrite).
    exact Hmc.
  - unfold write_mscratch_state.
    rewrite register_lookup_set_other by reflexivity.
    rewrite (csr_write_mscratch_preserves_mcountinhibit cs cs' v Hwrite).
    exact Hmi.
  - unfold write_mscratch_state.
    rewrite register_lookup_set_other.
    rewrite (csr_write_mscratch_preserves_menvcfg cs cs' v Hwrite).
    exact Hme.
    apply register_bitvector_64_beq_false.
    rewrite menvcfg_num_eq, mscratch_num_eq. lia.
Qed.

Lemma R_machine_extra_csrs_xwrite cs s rd v :
  R_machine_extra_csrs cs s ->
  R_machine_extra_csrs cs (sail_xwrite s rd v).
Proof.
  intros H. destruct H as [Hms Hmc Hmi Hme].
  split.
  - erewrite sail_xwrite_lookup_other; [exact Hms |].
    intros x Hx. apply register_bitvector_64_beq_false.
    pose proof (sail_xreg_ordinal_range rd x Hx) as Hr.
    rewrite mscratch_num_eq. lia.
  - erewrite sail_xwrite_lookup_other; [exact Hmc |].
    intros x Hx. reflexivity.
  - erewrite sail_xwrite_lookup_other; [exact Hmi |].
    intros x Hx. reflexivity.
  - erewrite sail_xwrite_lookup_other; [exact Hme |].
    intros x Hx. apply register_bitvector_64_beq_false.
    pose proof (sail_xreg_ordinal_range rd x Hx) as Hr.
    rewrite menvcfg_num_eq. lia.
Qed.

Lemma R_me_mscratch_xwrite cs s rd w :
  R_machine_extra_csrs cs s ->
  ST.register_lookup plain_mscratch_reg (sail_xwrite s rd w) = csr_mscratch cs.
Proof.
  intro H. exact (R_me_mscratch cs _
    (R_machine_extra_csrs_xwrite cs s rd w H)).
Qed.

Lemma R_me_mscratch_write_xwrite cs cs' s v rd w :
  R_machine_extra_csrs cs s ->
  csr_write cs PrivM plain_mscratch_addr v = Some cs' ->
  ST.register_lookup plain_mscratch_reg
    (sail_xwrite (write_mscratch_state s v) rd w) = csr_mscratch cs'.
Proof.
  intros H Hw. exact (R_me_mscratch cs' _
    (R_machine_extra_csrs_xwrite cs' (write_mscratch_state s v) rd w
      (R_machine_extra_csrs_mscratch_write cs cs' s v H Hw))).
Qed.

Lemma R_xregs_write_mscratch_state h s v :
  R_xregs h s -> R_xregs h (write_mscratch_state s v).
Proof.
  intros H r. unfold sail_xread, write_mscratch_state.
  destruct (sail_xreg r) as [x|] eqn:Hx.
  - rewrite register_lookup_set_other.
    + rewrite (H r). unfold sail_xread. rewrite Hx. reflexivity.
    + apply register_bitvector_64_beq_false.
      pose proof (sail_xreg_ordinal_range r x Hx) as Hr.
      rewrite mscratch_num_eq. lia.
  - rewrite (H r). unfold sail_xread. rewrite Hx. reflexivity.
Qed.

Lemma R_xregs_xwrite_mscratch h s rd v w :
  R_xregs h s ->
  R_xregs (write_xreg h rd v)
    (sail_xwrite (write_mscratch_state s w) rd v).
Proof.
  intro H. apply R_xregs_write. now apply R_xregs_write_mscratch_state.
Qed.

Theorem sail_write_mscratch_agrees s cs cs' v :
  R_machine_extra_csrs cs s ->
  csr_write cs PrivM plain_mscratch_addr v = Some cs' ->
  exists tr,
    sail_run (with_registers reject_effects)
      (Sail.write_CSR plain_mscratch_addr v) s
      (@Values.Ok word64 unit v) (write_mscratch_state s v) tr /\
    R_machine_extra_csrs cs' (write_mscratch_state s v) /\
    ST.register_lookup plain_mscratch_reg (write_mscratch_state s v) =
      csr_mscratch cs'.
Proof.
  intros Hrel Hwrite.
  destruct (sail_write_mscratch_exact reject_effects s v) as [tr Hrun].
  pose proof (R_machine_extra_csrs_mscratch_write cs cs' s v Hrel Hwrite)
    as Hrel'.
  exists tr. split; [exact Hrun |]. split; [exact Hrel' |].
  unfold write_mscratch_state, plain_mscratch_reg.
  rewrite register_lookup_set_same.
  symmetry. exact (csr_write_mscratch_value cs cs' v Hwrite).
Qed.

(** ** The [doCSR] body for mscratch

    The three core lemmas below are the only places that unfold [doCSR].
    They step through the generated access check and the [read_CSR] /
    [write_CSR] / [wX_bits] effects using [sail_run_bind]. *)

Theorem doCSR_mscratch_write_core fallback s rd op (src : word64) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let wv := csr_write_val op (Sail.zeros' 64) src in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) op ST.CSRWrite)
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (write_mscratch_state s wv) rd (Sail.zeros' 64)) tr.
Proof.
  intros Hpriv wv.
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
  destruct (sail_write_mscratch_exact fallback s wv) as [trw Hw].
  destruct (sail_wX_bits_runs fallback (write_mscratch_state s wv) rd
    (Sail.zeros' 64)) as [trx Hx].
  exists (tr1 ++ tr2 ++ trw ++ trx ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta.
  rewrite Hpriv.
  rewrite check_CSR_result_mscratch_machine_write.
  rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hp2 |].
  cbn beta iota zeta. rewrite Hpriv.
  rewrite ext_check_CSR_true, sail_not_true.
  cbn beta iota zeta.
  rewrite eq_vec_mscratch_344, eq_vec_mscratch_144.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  rewrite generic_neq_csrwrite_self, generic_eq_csrwrite_csrread.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |].
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hx |].
  constructor.
Qed.

Theorem doCSR_mscratch_readwrite_core fallback s rd op (src old : word64) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  ST.register_lookup plain_mscratch_reg s = old ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) op ST.CSRReadWrite)
      s Sail.RETIRE_SUCCESS
      (sail_xwrite
        (write_mscratch_state s (csr_write_val op old src)) rd old) tr.
Proof.
  intros Hpriv Hold.
  destruct op.
  - (* CSRRW *)
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
    destruct (sail_read_mscratch_exact fallback s) as [trr Hr].
    destruct (sail_write_mscratch_exact fallback s src) as [trw Hw].
    destruct (sail_wX_bits_runs fallback (write_mscratch_state s src) rd old)
      as [trx Hx].
    exists (tr1 ++ tr2 ++ trr ++ trw ++ trx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp1 |].
    cbn beta iota zeta. rewrite Hpriv.
    rewrite check_CSR_result_mscratch_machine_rw.
    rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hp2 |].
    cbn beta iota zeta. rewrite Hpriv.
    rewrite ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta.
    rewrite eq_vec_mscratch_344, eq_vec_mscratch_144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    rewrite Hold. cbn [csr_write_val].
    eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hx |].
    constructor.
  - (* CSRRS *)
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
    destruct (sail_read_mscratch_exact fallback s) as [trr Hr].
    destruct (sail_write_mscratch_exact fallback s
      (@or_vec 64 old src)) as [trw Hw].
    destruct (sail_wX_bits_runs fallback
      (write_mscratch_state s (@or_vec 64 old src)) rd old) as [trx Hx].
    exists (tr1 ++ tr2 ++ trr ++ trw ++ trx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp1 |].
    cbn beta iota zeta. rewrite Hpriv.
    rewrite check_CSR_result_mscratch_machine_rw.
    rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hp2 |].
    cbn beta iota zeta. rewrite Hpriv.
    rewrite ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta.
    rewrite eq_vec_mscratch_344, eq_vec_mscratch_144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    rewrite Hold. cbn [csr_write_val].
    eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hx |].
    constructor.
  - (* CSRRC *)
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
    destruct (sail_read_mscratch_exact fallback s) as [trr Hr].
    destruct (sail_write_mscratch_exact fallback s
      (@and_vec 64 old (@not_vec 64 src))) as [trw Hw].
    destruct (sail_wX_bits_runs fallback
      (write_mscratch_state s (@and_vec 64 old (@not_vec 64 src))) rd old)
      as [trx Hx].
    exists (tr1 ++ tr2 ++ trr ++ trw ++ trx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp1 |].
    cbn beta iota zeta. rewrite Hpriv.
    rewrite check_CSR_result_mscratch_machine_rw.
    rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hp2 |].
    cbn beta iota zeta. rewrite Hpriv.
    rewrite ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta.
    rewrite eq_vec_mscratch_344, eq_vec_mscratch_144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    rewrite Hold. cbn [csr_write_val].
    eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hx |].
    constructor.
Qed.

Theorem doCSR_mscratch_read_core fallback s rd op (src old : word64) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  ST.register_lookup plain_mscratch_reg s = old ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) op ST.CSRRead)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd old) tr.
Proof.
  intros Hpriv Hold.
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
  destruct (sail_read_mscratch_exact fallback s) as [trr Hr].
  destruct (sail_wX_bits_runs fallback s rd old) as [trw Hw].
  exists (tr1 ++ tr2 ++ trr ++ trw ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta.
  rewrite Hpriv, check_CSR_result_mscratch_machine_read.
  rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hp2 |].
  cbn beta iota zeta. rewrite Hpriv.
  rewrite ext_check_CSR_true, sail_not_true.
  cbn beta iota zeta.
  rewrite eq_vec_mscratch_344, eq_vec_mscratch_144.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hr |].
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  rewrite Hold.
  eapply sail_run_bind; [exact Hw |].
  constructor.
Qed.

(** ** Op-specific exact bodies *)

Theorem doCSR_csrrw_mscratch_machine fallback s rd (src : word64) (b : bool) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let old := ST.register_lookup plain_mscratch_reg s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
       then sail_xwrite (write_mscratch_state s src) rd (Sail.zeros' 64)
       else sail_xwrite (write_mscratch_state s src) rd old) tr.
Proof.
  intros Hpriv old.
  destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg) eqn:Hz.
  - cbn [Sail.csr_access_type].
    destruct (doCSR_mscratch_write_core fallback s rd ST.CSRRW src Hpriv)
      as [tr H].
    exists tr. cbn [csr_write_val]. exact H.
  - cbn [Sail.csr_access_type].
    destruct (doCSR_mscratch_readwrite_core fallback s rd ST.CSRRW src
      (ST.register_lookup plain_mscratch_reg s) Hpriv eq_refl) as [tr H].
    exists tr. cbn [csr_write_val]. exact H.
Qed.

Theorem doCSR_csrrs_mscratch_machine fallback s rd (src : word64) (z : bool) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let old := ST.register_lookup plain_mscratch_reg s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) ST.CSRRS
        (Sail.csr_access_type ST.CSRRS
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd old
       else sail_xwrite
         (write_mscratch_state s (bv_or old src)) rd old) tr.
Proof.
  intros Hpriv old.
  destruct z.
  - assert (Hacc : Sail.csr_access_type ST.CSRRS
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true = ST.CSRRead)
      by reflexivity.
    rewrite Hacc. cbn.
    destruct (doCSR_mscratch_read_core fallback s rd ST.CSRRS src old Hpriv eq_refl)
      as [tr H].
    exact (ex_intro _ tr H).
  - assert (Hacc : Sail.csr_access_type ST.CSRRS
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) false = ST.CSRReadWrite)
      by reflexivity.
    rewrite Hacc. cbn.
    destruct (doCSR_mscratch_readwrite_core fallback s rd ST.CSRRS src old
      Hpriv eq_refl) as [tr H].
    exists tr. cbn [csr_write_val]. exact H.
Qed.

Theorem doCSR_csrrc_mscratch_machine fallback s rd (src : word64) (z : bool) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let old := ST.register_lookup plain_mscratch_reg s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) ST.CSRRC
        (Sail.csr_access_type ST.CSRRC
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd old
       else sail_xwrite
         (write_mscratch_state s (bv_and old (bv_not src))) rd old) tr.
Proof.
  intros Hpriv old.
  destruct z.
  - assert (Hacc : Sail.csr_access_type ST.CSRRC
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true = ST.CSRRead)
      by reflexivity.
    rewrite Hacc. cbn.
    destruct (doCSR_mscratch_read_core fallback s rd ST.CSRRC src old Hpriv eq_refl)
      as [tr H].
    exact (ex_intro _ tr H).
  - assert (Hacc : Sail.csr_access_type ST.CSRRC
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) false = ST.CSRReadWrite)
      by reflexivity.
    rewrite Hacc. cbn.
    destruct (doCSR_mscratch_readwrite_core fallback s rd ST.CSRRC src old
      Hpriv eq_refl) as [tr H].
    exists tr. cbn [csr_write_val]. exact H.
Qed.

(** ** Agreement with the handwritten [csr_read] / [csr_write] *)

Theorem doCSR_csrrw_mscratch_agrees h s cs cs' rd (src : word64) b :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  R_xregs h s ->
  R_machine_extra_csrs cs s ->
  csr_write cs PrivM plain_mscratch_addr src = Some cs' ->
  exists s_body tr,
    sail_run (with_registers reject_effects)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS s_body tr /\
    s_body =
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
       then sail_xwrite (write_mscratch_state s src) rd (Sail.zeros' 64)
       else sail_xwrite (write_mscratch_state s src) rd
         (ST.register_lookup plain_mscratch_reg s)) /\
    R_machine_extra_csrs cs' s_body /\
    ST.register_lookup plain_mscratch_reg s_body = csr_mscratch cs' /\
    R_xregs
      (write_xreg h rd
        (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
         then Sail.zeros' 64
         else ST.register_lookup plain_mscratch_reg s)) s_body.
Proof.
  intros Hpriv Hx Hrel Hwrite.
  destruct (doCSR_csrrw_mscratch_machine reject_effects s rd src b Hpriv)
    as [tr Hrun].
  exists (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
          then sail_xwrite (write_mscratch_state s src) rd (Sail.zeros' 64)
          else sail_xwrite (write_mscratch_state s src) rd
            (ST.register_lookup plain_mscratch_reg s)), tr.
  split; [exact Hrun |]. split; [reflexivity |].
  destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg) eqn:Hz;
    cbn [csr_write_val].
  - split.
    + apply R_machine_extra_csrs_xwrite.
      exact (R_machine_extra_csrs_mscratch_write cs cs' s src Hrel Hwrite).
    + split.
      * apply (R_me_mscratch_write_xwrite cs cs' s src rd); assumption.
      * apply R_xregs_xwrite_mscratch. exact Hx.
  - split.
    + apply R_machine_extra_csrs_xwrite.
      exact (R_machine_extra_csrs_mscratch_write cs cs' s src Hrel Hwrite).
    + split.
      * apply (R_me_mscratch_write_xwrite cs cs' s src rd); assumption.
      * apply R_xregs_xwrite_mscratch. exact Hx.
Qed.

Theorem doCSR_csrrs_mscratch_read_agrees h s cs rd (src : word64) b :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  R_xregs h s ->
  R_machine_extra_csrs cs s ->
  b = true ->
  exists s_body tr,
    sail_run (with_registers reject_effects)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) ST.CSRRS
        (Sail.csr_access_type ST.CSRRS
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS s_body tr /\
    s_body = sail_xwrite s rd (ST.register_lookup plain_mscratch_reg s) /\
    R_machine_extra_csrs cs s_body /\
    ST.register_lookup plain_mscratch_reg s_body = csr_mscratch cs /\
    R_xregs (write_xreg h rd (ST.register_lookup plain_mscratch_reg s))
      s_body.
Proof.
  intros Hpriv Hx Hrel Hb. subst b.
  destruct (doCSR_csrrs_mscratch_machine reject_effects s rd src true Hpriv)
    as [tr Hrun].
  exists (sail_xwrite s rd (ST.register_lookup plain_mscratch_reg s)), tr.
  split; [exact Hrun |]. split; [reflexivity |].
  split.
  - apply R_machine_extra_csrs_xwrite. exact Hrel.
  - split.
    + apply R_me_mscratch_xwrite. exact Hrel.
    + apply R_xregs_write. exact Hx.
Qed.

Theorem doCSR_csrrs_mscratch_readwrite_agrees h s cs cs' rd
    (src : word64) b :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  R_xregs h s ->
  R_machine_extra_csrs cs s ->
  b = false ->
  csr_write cs PrivM plain_mscratch_addr
    (bv_or (ST.register_lookup plain_mscratch_reg s) src) = Some cs' ->
  exists s_body tr,
    sail_run (with_registers reject_effects)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) ST.CSRRS
        (Sail.csr_access_type ST.CSRRS
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS s_body tr /\
    s_body =
      sail_xwrite
        (write_mscratch_state s
          (bv_or (ST.register_lookup plain_mscratch_reg s) src))
        rd (ST.register_lookup plain_mscratch_reg s) /\
    R_machine_extra_csrs cs' s_body /\
    ST.register_lookup plain_mscratch_reg s_body = csr_mscratch cs' /\
    R_xregs (write_xreg h rd (ST.register_lookup plain_mscratch_reg s))
      s_body.
Proof.
  intros Hpriv Hx Hrel Hb Hwrite. subst b.
  destruct (doCSR_csrrs_mscratch_machine reject_effects s rd src false Hpriv)
    as [tr Hrun].
  exists (sail_xwrite
    (write_mscratch_state s
      (bv_or (ST.register_lookup plain_mscratch_reg s) src))
    rd (ST.register_lookup plain_mscratch_reg s)), tr.
  split; [exact Hrun |]. split; [reflexivity |].
  pose proof (R_machine_extra_csrs_mscratch_write cs cs' s
    (bv_or (ST.register_lookup plain_mscratch_reg s) src) Hrel Hwrite)
    as Hrel'.
  split.
  - apply R_machine_extra_csrs_xwrite. exact Hrel'.
  - split.
    + apply (R_me_mscratch_write_xwrite cs cs' s _ rd); assumption.
    + apply R_xregs_xwrite_mscratch. exact Hx.
Qed.

Theorem doCSR_csrrc_mscratch_read_agrees h s cs rd (src : word64) b :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  R_xregs h s ->
  R_machine_extra_csrs cs s ->
  b = true ->
  exists s_body tr,
    sail_run (with_registers reject_effects)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) ST.CSRRC
        (Sail.csr_access_type ST.CSRRC
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS s_body tr /\
    s_body = sail_xwrite s rd (ST.register_lookup plain_mscratch_reg s) /\
    R_machine_extra_csrs cs s_body /\
    ST.register_lookup plain_mscratch_reg s_body = csr_mscratch cs /\
    R_xregs (write_xreg h rd (ST.register_lookup plain_mscratch_reg s))
      s_body.
Proof.
  intros Hpriv Hx Hrel Hb. subst b.
  destruct (doCSR_csrrc_mscratch_machine reject_effects s rd src true Hpriv)
    as [tr Hrun].
  exists (sail_xwrite s rd (ST.register_lookup plain_mscratch_reg s)), tr.
  split; [exact Hrun |]. split; [reflexivity |].
  split.
  - apply R_machine_extra_csrs_xwrite. exact Hrel.
  - split.
    + apply R_me_mscratch_xwrite. exact Hrel.
    + apply R_xregs_write. exact Hx.
Qed.

Theorem doCSR_csrrc_mscratch_readwrite_agrees h s cs cs' rd
    (src : word64) b :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  R_xregs h s ->
  R_machine_extra_csrs cs s ->
  b = false ->
  csr_write cs PrivM plain_mscratch_addr
    (bv_and (ST.register_lookup plain_mscratch_reg s) (bv_not src)) = Some cs' ->
  exists s_body tr,
    sail_run (with_registers reject_effects)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) ST.CSRRC
        (Sail.csr_access_type ST.CSRRC
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS s_body tr /\
    s_body =
      sail_xwrite
        (write_mscratch_state s
          (bv_and (ST.register_lookup plain_mscratch_reg s) (bv_not src)))
        rd (ST.register_lookup plain_mscratch_reg s) /\
    R_machine_extra_csrs cs' s_body /\
    ST.register_lookup plain_mscratch_reg s_body = csr_mscratch cs' /\
    R_xregs (write_xreg h rd (ST.register_lookup plain_mscratch_reg s))
      s_body.
Proof.
  intros Hpriv Hx Hrel Hb Hwrite. subst b.
  destruct (doCSR_csrrc_mscratch_machine reject_effects s rd src false Hpriv)
    as [tr Hrun].
  exists (sail_xwrite
    (write_mscratch_state s
      (bv_and (ST.register_lookup plain_mscratch_reg s) (bv_not src)))
    rd (ST.register_lookup plain_mscratch_reg s)), tr.
  split; [exact Hrun |]. split; [reflexivity |].
  pose proof (R_machine_extra_csrs_mscratch_write cs cs' s
    (bv_and (ST.register_lookup plain_mscratch_reg s) (bv_not src)) Hrel Hwrite)
    as Hrel'.
  split.
  - apply R_machine_extra_csrs_xwrite. exact Hrel'.
  - split.
    + apply (R_me_mscratch_write_xwrite cs cs' s _ rd); assumption.
    + apply R_xregs_xwrite_mscratch. exact Hx.
Qed.
