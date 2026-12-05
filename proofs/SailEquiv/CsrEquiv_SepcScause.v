(** * Supervisor CSR equivalence: [sepc] (0x141) and [scause] (0x142)

    This file extends the checked supervisor-CSR development in
    [CsrEquiv_SupervisorRw.v] / [CsrEquiv_StvalWrite.v] to the two supervisor
    trap CSRs [sepc] and [scause].

    Both addresses have the same generated access check as the other
    supervisor CSRs: in machine mode it succeeds exactly when [Ext_S] is
    enabled.  Their value paths are slightly richer than [sscratch]/[stval]:

    - [sepc] reads through Sail's [get_xepc]/[align_pc], which is the identity
      when the stored EPC is aligned; writes go through [legalize_xepc], which
      agrees with the handwritten [legalize_epc].
    - [scause] reads the plain register; writes run [legalize_cause], which can
      keep the old value for an invalid cause.  The write theorems therefore
      take the standard successful-legalization premise, exactly as the
      corresponding general CSR development does.

    The file proves exact Sail runs, agreement with the handwritten
    [csr_read]/[csr_write], preservation of [R_supervisor_csrs], factored
    [doCSR] cores, and the CSRRW/CSRRS/CSRRC machine theorems.  No axioms,
    admits, or symbolic [vm_compute] on register states are used. *)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailWordOps XRegBridge ClockBridge SailPostlude
  SailIrqUpdate CsrEquiv_PlainRw CsrEquiv_SupervisorRw CsrEquiv_StvalWrite
  HartStateEquiv TrapEquivEntry PrivEquiv_MretSret.

Import ListNotations.
Open Scope Z_scope.

Local Instance sepcscause_regidx_eq_dec : EqDecision ST.regidx :=
  ST.Decidable_eq_regidx.
Local Instance sepcscause_access_eq_dec : EqDecision ST.CSRAccessType :=
  ST.Decidable_eq_CSRAccessType.

(** ** Addresses and registers *)

Definition plain_sepc_addr : mword 12 := Z_to_bv 12 0x141.
Definition plain_sepc_reg : ST.register := ST.R_bitvector_64 ST.sepc.

Definition plain_scause_addr : mword 12 := Z_to_bv 12 0x142.
Definition plain_scause_reg : ST.register := ST.R_bitvector_64 ST.scause.

(** ** Exact Sail reads *)

Lemma sail_read_scause_exact fallback s :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR plain_scause_addr) s
    (ST.register_lookup plain_scause_reg s) s tr.
Proof.
  intro Hpriv.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
      if Sail.privLevel_is_virtual p
      then ST.Defs.read_reg (ST.R_bitvector_64 ST.vscause)
      else ST.Defs.read_reg plain_scause_reg)) s
      (ST.register_lookup plain_scause_reg s) s tr).
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s plain_scause_reg) as [tr2 Hp2].
  exists (tr1 ++ tr2)%list.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv, privLevel_is_virtual_machine.
  cbn beta iota zeta. exact Hp2.
Qed.

Lemma sail_get_xepc_supervisor :
  Sail.get_xepc ST.Supervisor =
  ST.Defs.bind (ST.Defs.read_reg plain_sepc_reg) (fun w => Sail.align_pc w).
Proof. reflexivity. Qed.

Lemma sail_read_sepc_exact fallback s :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.align_pc (ST.register_lookup plain_sepc_reg s)) s
    (ST.register_lookup plain_sepc_reg s) s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR plain_sepc_addr) s
    (ST.register_lookup plain_sepc_reg s) s tr.
Proof.
  intros Hpriv [ta Ha].
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
      Sail.get_xepc
        (if Sail.privLevel_is_virtual p
         then ST.VirtualSupervisor else ST.Supervisor))) s
      (ST.register_lookup plain_sepc_reg s) s tr).
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s plain_sepc_reg) as [tr2 Hp2].
  exists (tr1 ++ tr2 ++ ta)%list.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv, privLevel_is_virtual_machine.
  cbn beta iota zeta. rewrite sail_get_xepc_supervisor.
  eapply sail_run_bind; [exact Hp2 |].
  cbn beta iota zeta. exact Ha.
Qed.

Lemma sail_read_sepc_aligned_exact fallback s :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  epc_aligned (ST.register_lookup sail_misa_reg s)
    (ST.register_lookup plain_sepc_reg s) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR plain_sepc_addr) s
    (ST.register_lookup plain_sepc_reg s) s tr.
Proof.
  intros Hpriv Hal.
  destruct (align_pc_noop_runs fallback s
    (ST.register_lookup plain_sepc_reg s) Hal) as [ta Ha].
  apply (sail_read_sepc_exact fallback s Hpriv).
  exists ta. exact Ha.
Qed.

(** ** Exact Sail writes *)

Lemma sail_set_xepc_supervisor (v : word64) :
  Sail.set_xepc ST.Supervisor v =
  ST.Defs.bind (Sail.legalize_xepc v) (fun target =>
    ST.Defs.bind (ST.Defs.write_reg plain_sepc_reg target)
      (fun _ => ST.returnM target)).
Proof. reflexivity. Qed.

Lemma sail_write_sepc_exact fallback s (v : word64) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR plain_sepc_addr v) s
    (@Values.Ok word64 unit (legalize_epc v))
    (ST.register_set plain_sepc_reg (legalize_epc v) s) tr.
Proof.
  intro Hpriv.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
      ST.Defs.bind
        (Sail.set_xepc
          (if Sail.privLevel_is_virtual p
           then ST.VirtualSupervisor else ST.Supervisor) v)
        (fun w => ST.returnM (@Values.Ok word64 unit w)))) s
      (@Values.Ok word64 unit (legalize_epc v))
      (ST.register_set plain_sepc_reg (legalize_epc v) s) tr).
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (write_reg_runs fallback s plain_sepc_reg (legalize_epc v)) as [tw Hw].
  exists (tr1 ++ tw ++ [])%list.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv, privLevel_is_virtual_machine.
  cbn beta iota zeta. rewrite sail_set_xepc_supervisor.
  rewrite sail_legalize_xepc_agrees, bind_returnM_m. cbn beta iota zeta.
  eapply (sail_run_bind (S := ST.regstate) (with_registers fallback)
    (ST.Defs.write_reg plain_sepc_reg (legalize_epc v))).
  exact Hw.
  cbn beta iota zeta. constructor.
Qed.

Lemma sail_write_scause_legalized fallback s (v wv : word64) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  Sail.legalize_cause (ST.register_lookup plain_scause_reg s) v true =
    ST.returnM wv ->
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR plain_scause_addr v) s
    (@Values.Ok word64 unit wv)
    (ST.register_set plain_scause_reg wv s) tr.
Proof.
  intros Hpriv Hlegal.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
      if Sail.privLevel_is_virtual p then
        ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.vscause))
          (fun old => ST.Defs.bind (Sail.legalize_cause old v true)
            (fun w => ST.Defs.bind
              (ST.Defs.write_reg (ST.R_bitvector_64 ST.vscause) w)
              (fun _ => ST.Defs.bind
                (ST.Defs.read_reg (ST.R_bitvector_64 ST.vscause))
                (fun x => ST.returnM (@Values.Ok word64 unit x)))))
      else
        ST.Defs.bind (ST.Defs.read_reg plain_scause_reg)
          (fun old => ST.Defs.bind (Sail.legalize_cause old v true)
            (fun w => ST.Defs.bind (ST.Defs.write_reg plain_scause_reg w)
              (fun _ => ST.Defs.bind (ST.Defs.read_reg plain_scause_reg)
                (fun x => ST.returnM (@Values.Ok word64 unit x))))))) s
      (@Values.Ok word64 unit wv)
      (ST.register_set plain_scause_reg wv s) tr).
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s plain_scause_reg) as [tr2 Hp2].
  destruct (write_reg_runs fallback s plain_scause_reg wv) as [tw Hw].
  destruct (sail_read_reg_runs fallback (ST.register_set plain_scause_reg wv s)
    plain_scause_reg) as [tr3 Hr].
  exists (tr1 ++ tr2 ++ tw ++ tr3 ++ [])%list.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv, privLevel_is_virtual_machine.
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hp2 |].
  cbn beta iota zeta. rewrite Hlegal, bind_returnM_m.
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |].
  cbn beta iota zeta. rewrite register_lookup_set_same in Hr.
  eapply sail_run_bind; [exact Hr |].
  constructor.
Qed.

Lemma sail_write_scause_exact fallback s (v : word64) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  Sail.legalize_cause (ST.register_lookup plain_scause_reg s) v true =
    ST.returnM v ->
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR plain_scause_addr v) s
    (@Values.Ok word64 unit v)
    (ST.register_set plain_scause_reg v s) tr.
Proof. intros. eapply sail_write_scause_legalized; eassumption. Qed.

(** ** Agreement with the handwritten [csr_read] *)

Lemma csr_read_sepc_machine cfg cs irqs mtime :
  csr_read cfg cs PrivM irqs mtime plain_sepc_addr = Some (csr_sepc cs).
Proof. vm_compute. reflexivity. Qed.

Lemma csr_read_scause_machine cfg cs irqs mtime :
  csr_read cfg cs PrivM irqs mtime plain_scause_addr = Some (csr_scause cs).
Proof. vm_compute. reflexivity. Qed.

Theorem sail_read_sepc_agrees cfg cs irqs mtime s :
  R_supervisor_csrs cs s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  epc_aligned (ST.register_lookup sail_misa_reg s) (csr_sepc cs) ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR plain_sepc_addr) s (csr_sepc cs) s tr /\
  csr_read cfg cs PrivM irqs mtime plain_sepc_addr = Some (csr_sepc cs).
Proof.
  intros Hrel Hpriv Hal.
  assert (Hal' : epc_aligned (ST.register_lookup sail_misa_reg s)
      (ST.register_lookup plain_sepc_reg s)).
  { unfold plain_sepc_reg. rewrite (R_sc_sepc cs s Hrel). exact Hal. }
  destruct (sail_read_sepc_aligned_exact reject_effects s Hpriv Hal')
    as [tr Hrun].
  exists tr. split; [|apply csr_read_sepc_machine].
  unfold plain_sepc_reg in Hrun.
  now rewrite (R_sc_sepc cs s Hrel) in Hrun.
Qed.

Theorem sail_read_scause_agrees cfg cs irqs mtime s :
  R_supervisor_csrs cs s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR plain_scause_addr) s (csr_scause cs) s tr /\
  csr_read cfg cs PrivM irqs mtime plain_scause_addr = Some (csr_scause cs).
Proof.
  intros Hrel Hpriv.
  destruct (sail_read_scause_exact reject_effects s Hpriv) as [tr Hrun].
  exists tr. split; [|apply csr_read_scause_machine].
  unfold plain_scause_reg in Hrun.
  now rewrite (R_sc_scause cs s Hrel) in Hrun.
Qed.

(** ** [csr_write] value and frame lemmas *)

Lemma csr_write_sepc_value cs cs' v :
  csr_write cs PrivM plain_sepc_addr v = Some cs' ->
  csr_sepc cs' = legalize_epc v.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_sepc_preserves_stvec cs cs' v :
  csr_write cs PrivM plain_sepc_addr v = Some cs' ->
  csr_stvec cs' = csr_stvec cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_sepc_preserves_sscratch cs cs' v :
  csr_write cs PrivM plain_sepc_addr v = Some cs' ->
  csr_sscratch cs' = csr_sscratch cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_sepc_preserves_scause cs cs' v :
  csr_write cs PrivM plain_sepc_addr v = Some cs' ->
  csr_scause cs' = csr_scause cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_sepc_preserves_stval cs cs' v :
  csr_write cs PrivM plain_sepc_addr v = Some cs' ->
  csr_stval cs' = csr_stval cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_sepc_preserves_satp cs cs' v :
  csr_write cs PrivM plain_sepc_addr v = Some cs' ->
  csr_satp cs' = csr_satp cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_sepc_preserves_scounteren cs cs' v :
  csr_write cs PrivM plain_sepc_addr v = Some cs' ->
  csr_scounteren cs' = csr_scounteren cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_sepc_preserves_senvcfg cs cs' v :
  csr_write cs PrivM plain_sepc_addr v = Some cs' ->
  csr_senvcfg cs' = csr_senvcfg cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_sepc_preserves_stimecmp cs cs' v :
  csr_write cs PrivM plain_sepc_addr v = Some cs' ->
  csr_stimecmp cs' = csr_stimecmp cs.
Proof. intro H. inversion H. reflexivity. Qed.

Definition scause_write_value (cs : CsrState) (v : word64) : word64 :=
  legalize_cause_rva20s64 (csr_scause cs) v true.

Lemma csr_write_scause_value cs cs' v :
  csr_write cs PrivM plain_scause_addr v = Some cs' ->
  csr_scause cs' = scause_write_value cs v.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_scause_preserves_stvec cs cs' v :
  csr_write cs PrivM plain_scause_addr v = Some cs' ->
  csr_stvec cs' = csr_stvec cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_scause_preserves_sscratch cs cs' v :
  csr_write cs PrivM plain_scause_addr v = Some cs' ->
  csr_sscratch cs' = csr_sscratch cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_scause_preserves_sepc cs cs' v :
  csr_write cs PrivM plain_scause_addr v = Some cs' ->
  csr_sepc cs' = csr_sepc cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_scause_preserves_stval cs cs' v :
  csr_write cs PrivM plain_scause_addr v = Some cs' ->
  csr_stval cs' = csr_stval cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_scause_preserves_satp cs cs' v :
  csr_write cs PrivM plain_scause_addr v = Some cs' ->
  csr_satp cs' = csr_satp cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_scause_preserves_scounteren cs cs' v :
  csr_write cs PrivM plain_scause_addr v = Some cs' ->
  csr_scounteren cs' = csr_scounteren cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_scause_preserves_senvcfg cs cs' v :
  csr_write cs PrivM plain_scause_addr v = Some cs' ->
  csr_senvcfg cs' = csr_senvcfg cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_scause_preserves_stimecmp cs cs' v :
  csr_write cs PrivM plain_scause_addr v = Some cs' ->
  csr_stimecmp cs' = csr_stimecmp cs.
Proof. intro H. inversion H. reflexivity. Qed.

(** ** [R_supervisor_csrs] preservation *)

Lemma R_supervisor_csrs_sepc_write cs cs' s v :
  R_supervisor_csrs cs s ->
  csr_write cs PrivM plain_sepc_addr v = Some cs' ->
  R_supervisor_csrs cs'
    (ST.register_set plain_sepc_reg (legalize_epc v) s).
Proof.
  intros H Hw.
  destruct H as [Hstvec Hss Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg
    Hstimecmp].
  constructor.
  - unfold plain_sepc_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_sepc_preserves_stvec cs cs' v Hw). exact Hstvec.
    + apply register_bitvector_64_beq_false. rewrite stvec_num_eq, sepc_num_eq. lia.
  - unfold plain_sepc_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_sepc_preserves_sscratch cs cs' v Hw). exact Hss.
    + apply register_bitvector_64_beq_false. rewrite sscratch_num_eq, sepc_num_eq. lia.
  - unfold plain_sepc_reg. rewrite register_lookup_set_same.
    symmetry. exact (csr_write_sepc_value cs cs' v Hw).
  - unfold plain_sepc_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_sepc_preserves_scause cs cs' v Hw). exact Hscause.
    + apply register_bitvector_64_beq_false. rewrite scause_num_eq, sepc_num_eq. lia.
  - unfold plain_sepc_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_sepc_preserves_stval cs cs' v Hw). exact Hstval.
    + apply register_bitvector_64_beq_false. rewrite stval_num_eq, sepc_num_eq. lia.
  - unfold plain_sepc_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_sepc_preserves_satp cs cs' v Hw). exact Hsatp.
    + apply register_bitvector_64_beq_false. rewrite satp_num_eq, sepc_num_eq. lia.
  - unfold plain_sepc_reg. rewrite register_lookup_set_other by reflexivity.
    rewrite (csr_write_sepc_preserves_scounteren cs cs' v Hw). exact Hscounteren.
  - unfold plain_sepc_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_sepc_preserves_senvcfg cs cs' v Hw). exact Hsenvcfg.
    + apply register_bitvector_64_beq_false. rewrite senvcfg_num_eq, sepc_num_eq. lia.
  - unfold plain_sepc_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_sepc_preserves_stimecmp cs cs' v Hw). exact Hstimecmp.
    + apply register_bitvector_64_beq_false. rewrite stimecmp_num_eq, sepc_num_eq. lia.
Qed.

Lemma R_supervisor_csrs_scause_write cs cs' s v :
  R_supervisor_csrs cs s ->
  scause_write_value cs v = v ->
  csr_write cs PrivM plain_scause_addr v = Some cs' ->
  R_supervisor_csrs cs' (ST.register_set plain_scause_reg v s).
Proof.
  intros Hrel Hsource Hwrite.
  destruct Hrel as [Hstvec Hss Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg
    Hstimecmp].
  constructor.
  - unfold plain_scause_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_scause_preserves_stvec cs cs' v Hwrite). exact Hstvec.
    + apply register_bitvector_64_beq_false. rewrite stvec_num_eq, scause_num_eq. lia.
  - unfold plain_scause_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_scause_preserves_sscratch cs cs' v Hwrite). exact Hss.
    + apply register_bitvector_64_beq_false. rewrite sscratch_num_eq, scause_num_eq. lia.
  - unfold plain_scause_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_scause_preserves_sepc cs cs' v Hwrite). exact Hsepc.
    + apply register_bitvector_64_beq_false. rewrite sepc_num_eq, scause_num_eq. lia.
  - unfold plain_scause_reg. rewrite register_lookup_set_same.
    symmetry. rewrite (csr_write_scause_value cs cs' v Hwrite).
    exact Hsource.
  - unfold plain_scause_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_scause_preserves_stval cs cs' v Hwrite). exact Hstval.
    + apply register_bitvector_64_beq_false. rewrite stval_num_eq, scause_num_eq. lia.
  - unfold plain_scause_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_scause_preserves_satp cs cs' v Hwrite). exact Hsatp.
    + apply register_bitvector_64_beq_false. rewrite satp_num_eq, scause_num_eq. lia.
  - unfold plain_scause_reg. rewrite register_lookup_set_other by reflexivity.
    rewrite (csr_write_scause_preserves_scounteren cs cs' v Hwrite). exact Hscounteren.
  - unfold plain_scause_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_scause_preserves_senvcfg cs cs' v Hwrite). exact Hsenvcfg.
    + apply register_bitvector_64_beq_false. rewrite senvcfg_num_eq, scause_num_eq. lia.
  - unfold plain_scause_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_scause_preserves_stimecmp cs cs' v Hwrite). exact Hstimecmp.
    + apply register_bitvector_64_beq_false. rewrite stimecmp_num_eq, scause_num_eq. lia.
Qed.

(** ** Agreement with the handwritten [csr_write] *)

Theorem sail_write_sepc_agrees s cs cs' v :
  R_supervisor_csrs cs s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  csr_write cs PrivM plain_sepc_addr v = Some cs' ->
  exists tr,
    sail_run (with_registers reject_effects)
      (Sail.write_CSR plain_sepc_addr v) s
      (@Values.Ok word64 unit (legalize_epc v))
      (ST.register_set plain_sepc_reg (legalize_epc v) s) tr /\
    R_supervisor_csrs cs'
      (ST.register_set plain_sepc_reg (legalize_epc v) s) /\
    ST.register_lookup plain_sepc_reg
      (ST.register_set plain_sepc_reg (legalize_epc v) s) = csr_sepc cs'.
Proof.
  intros Hrel Hpriv Hwrite.
  destruct (sail_write_sepc_exact reject_effects s v Hpriv) as [tr Hrun].
  exists tr. split; [exact Hrun |]. split.
  - apply (R_supervisor_csrs_sepc_write cs cs' s v); assumption.
  - rewrite register_lookup_set_same.
    symmetry. exact (csr_write_sepc_value cs cs' v Hwrite).
Qed.

Theorem sail_write_scause_agrees s cs cs' v :
  R_supervisor_csrs cs s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  Sail.legalize_cause (ST.register_lookup plain_scause_reg s) v true =
    ST.returnM v ->
  scause_write_value cs v = v ->
  csr_write cs PrivM plain_scause_addr v = Some cs' ->
  exists tr,
    sail_run (with_registers reject_effects)
      (Sail.write_CSR plain_scause_addr v) s
      (@Values.Ok word64 unit v)
      (ST.register_set plain_scause_reg v s) tr /\
    R_supervisor_csrs cs' (ST.register_set plain_scause_reg v s) /\
    ST.register_lookup plain_scause_reg
      (ST.register_set plain_scause_reg v s) = csr_scause cs'.
Proof.
  intros Hrel Hpriv Hlegal Hsource Hwrite.
  destruct (sail_write_scause_exact reject_effects s v Hpriv Hlegal)
    as [tr Hrun].
  exists tr. split; [exact Hrun |]. split.
  - apply (R_supervisor_csrs_scause_write cs cs' s v); [exact Hrel | exact Hsource | exact Hwrite].
  - rewrite register_lookup_set_same.
    symmetry. rewrite (csr_write_scause_value cs cs' v Hwrite).
    exact Hsource.
Qed.

(** ** Address-specific [doCSR] branch tests *)

Lemma eq_vec_sepc_344 :
  @eq_vec 12 plain_sepc_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12)
       (HexString.Raw.to_N "344" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma eq_vec_sepc_144 :
  @eq_vec 12 plain_sepc_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12)
       (HexString.Raw.to_N "144" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma eq_vec_scause_344 :
  @eq_vec 12 plain_scause_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12)
       (HexString.Raw.to_N "344" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma eq_vec_scause_144 :
  @eq_vec 12 plain_scause_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12)
       (HexString.Raw.to_N "144" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

(** ** Access-check runs *)

Lemma check_CSR_sepc_machine_read :
  Sail.check_CSR plain_sepc_addr ST.Machine ST.CSRRead =
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S)
    (fun b => if b then ST.returnM true else ST.returnM false).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_sepc_machine_write :
  Sail.check_CSR plain_sepc_addr ST.Machine ST.CSRWrite =
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S)
    (fun b => if b then ST.returnM true else ST.returnM false).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_sepc_machine_rw :
  Sail.check_CSR plain_sepc_addr ST.Machine ST.CSRReadWrite =
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S)
    (fun b => if b then ST.returnM true else ST.returnM false).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_scause_machine_read :
  Sail.check_CSR plain_scause_addr ST.Machine ST.CSRRead =
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S)
    (fun b => if b then ST.returnM true else ST.returnM false).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_scause_machine_write :
  Sail.check_CSR plain_scause_addr ST.Machine ST.CSRWrite =
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S)
    (fun b => if b then ST.returnM true else ST.returnM false).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_scause_machine_rw :
  Sail.check_CSR plain_scause_addr ST.Machine ST.CSRReadWrite =
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S)
    (fun b => if b then ST.returnM true else ST.returnM false).
Proof. vm_compute. reflexivity. Qed.

Local Ltac sepcscause_check_run HS check_eq :=
  destruct HS as [trS Hsr];
  eexists;
  unfold Sail.check_CSR_result;
  rewrite (check_eq);
  eapply sail_run_bind;
  [ eapply sail_run_bind; [ exact Hsr | cbn beta iota zeta; constructor ]
  | cbn beta iota zeta; constructor ].

Lemma check_CSR_result_sepc_machine_read_runs fallback s
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result plain_sepc_addr ST.Machine ST.CSRRead)
    s (ST.CSR_Check_OK tt) s tr.
Proof. sepcscause_check_run HS check_CSR_sepc_machine_read. Qed.

Lemma check_CSR_result_sepc_machine_write_runs fallback s
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result plain_sepc_addr ST.Machine ST.CSRWrite)
    s (ST.CSR_Check_OK tt) s tr.
Proof. sepcscause_check_run HS check_CSR_sepc_machine_write. Qed.

Lemma check_CSR_result_sepc_machine_rw_runs fallback s
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result plain_sepc_addr ST.Machine ST.CSRReadWrite)
    s (ST.CSR_Check_OK tt) s tr.
Proof. sepcscause_check_run HS check_CSR_sepc_machine_rw. Qed.

Lemma check_CSR_result_scause_machine_read_runs fallback s
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result plain_scause_addr ST.Machine ST.CSRRead)
    s (ST.CSR_Check_OK tt) s tr.
Proof. sepcscause_check_run HS check_CSR_scause_machine_read. Qed.

Lemma check_CSR_result_scause_machine_write_runs fallback s
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result plain_scause_addr ST.Machine ST.CSRWrite)
    s (ST.CSR_Check_OK tt) s tr.
Proof. sepcscause_check_run HS check_CSR_scause_machine_write. Qed.

Lemma check_CSR_result_scause_machine_rw_runs fallback s
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result plain_scause_addr ST.Machine ST.CSRReadWrite)
    s (ST.CSR_Check_OK tt) s tr.
Proof. sepcscause_check_run HS check_CSR_scause_machine_rw. Qed.

Lemma check_CSR_result_sepc_machine_all_runs fallback s access
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result plain_sepc_addr ST.Machine access)
    s (ST.CSR_Check_OK tt) s tr.
Proof.
  destruct access.
  - apply check_CSR_result_sepc_machine_read_runs. exact HS.
  - apply check_CSR_result_sepc_machine_write_runs. exact HS.
  - apply check_CSR_result_sepc_machine_rw_runs. exact HS.
Qed.

Lemma check_CSR_result_scause_machine_all_runs fallback s access
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result plain_scause_addr ST.Machine access)
    s (ST.CSR_Check_OK tt) s tr.
Proof.
  destruct access.
  - apply check_CSR_result_scause_machine_read_runs. exact HS.
  - apply check_CSR_result_scause_machine_write_runs. exact HS.
  - apply check_CSR_result_scause_machine_rw_runs. exact HS.
Qed.

(** ** Factored [doCSR] cores for [sepc] *)

Theorem doCSR_sepc_write_core fallback s rd op (src wv : word64)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (H344 : @eq_vec 12 plain_sepc_addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "344" 0)) = false)
    (H144 : @eq_vec 12 plain_sepc_addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "144" 0)) = false)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result plain_sepc_addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hwv : wv = csr_write_val op (Sail.zeros' 64) src) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_sepc_addr src (ST.Regidx rd) op ST.CSRWrite)
      s Sail.RETIRE_SUCCESS
      (sail_xwrite
        (ST.register_set plain_sepc_reg (legalize_epc wv) s) rd
        (Sail.zeros' 64)) tr.
Proof.
  subst wv.
  destruct (Hcheck ST.CSRWrite) as [trc Hc].
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
  destruct (sail_write_sepc_exact fallback s
    (csr_write_val op (Sail.zeros' 64) src) Hpriv) as [trw Hw].
  destruct (sail_wX_bits_runs fallback
    (ST.register_set plain_sepc_reg
      (legalize_epc (csr_write_val op (Sail.zeros' 64) src)) s) rd
    (Sail.zeros' 64)) as [trx Hx].
  exists (tr1 ++ trc ++ tr2 ++ trw ++ trx ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv.
  eapply sail_run_bind; [exact Hc |].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hp2 |].
  cbn beta iota zeta. rewrite Hpriv.
  rewrite ext_check_CSR_true, sail_not_true.
  cbn beta iota zeta.
  rewrite H344, H144.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  rewrite generic_neq_csrwrite_self, generic_eq_csrwrite_csrread.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |].
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hx |].
  constructor.
Qed.

Theorem doCSR_sepc_readwrite_core fallback s rd op (src old wv : word64)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Hold : ST.register_lookup plain_sepc_reg s = old)
    (H344 : @eq_vec 12 plain_sepc_addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "344" 0)) = false)
    (H144 : @eq_vec 12 plain_sepc_addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "144" 0)) = false)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result plain_sepc_addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hread : exists tr, sail_run (with_registers fallback)
      (Sail.read_CSR plain_sepc_addr) s
      (ST.register_lookup plain_sepc_reg s) s tr)
    (Hwv : wv = csr_write_val op old src) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_sepc_addr src (ST.Regidx rd) op ST.CSRReadWrite)
      s Sail.RETIRE_SUCCESS
      (sail_xwrite
        (ST.register_set plain_sepc_reg (legalize_epc wv) s) rd old) tr.
Proof.
  destruct op; subst wv.
  - (* CSRRW *)
    destruct (Hcheck ST.CSRReadWrite) as [trc Hc].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
    destruct Hread as [trr Hr].
    destruct (sail_write_sepc_exact fallback s src Hpriv) as [trw Hw].
    destruct (sail_wX_bits_runs fallback
      (ST.register_set plain_sepc_reg (legalize_epc src) s) rd old)
      as [trx Hx].
    exists (tr1 ++ trc ++ tr2 ++ trr ++ trw ++ trx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp1 |].
    cbn beta iota zeta. rewrite Hpriv.
    eapply sail_run_bind; [exact Hc |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hp2 |].
    cbn beta iota zeta. rewrite Hpriv.
    rewrite ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta.
    rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    rewrite Hold. cbn [csr_write_val].
    eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hx |].
    constructor.
  - (* CSRRS *)
    destruct (Hcheck ST.CSRReadWrite) as [trc Hc].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
    destruct Hread as [trr Hr].
    destruct (sail_write_sepc_exact fallback s (@or_vec 64 old src) Hpriv)
      as [trw Hw].
    destruct (sail_wX_bits_runs fallback
      (ST.register_set plain_sepc_reg (legalize_epc (@or_vec 64 old src)) s)
      rd old) as [trx Hx].
    exists (tr1 ++ trc ++ tr2 ++ trr ++ trw ++ trx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp1 |].
    cbn beta iota zeta. rewrite Hpriv.
    eapply sail_run_bind; [exact Hc |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hp2 |].
    cbn beta iota zeta. rewrite Hpriv.
    rewrite ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta.
    rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    rewrite Hold. cbn [csr_write_val].
    eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hx |].
    constructor.
  - (* CSRRC *)
    destruct (Hcheck ST.CSRReadWrite) as [trc Hc].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
    destruct Hread as [trr Hr].
    destruct (sail_write_sepc_exact fallback s
      (@and_vec 64 old (@not_vec 64 src)) Hpriv) as [trw Hw].
    destruct (sail_wX_bits_runs fallback
      (ST.register_set plain_sepc_reg
        (legalize_epc (@and_vec 64 old (@not_vec 64 src))) s) rd old)
      as [trx Hx].
    exists (tr1 ++ trc ++ tr2 ++ trr ++ trw ++ trx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp1 |].
    cbn beta iota zeta. rewrite Hpriv.
    eapply sail_run_bind; [exact Hc |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hp2 |].
    cbn beta iota zeta. rewrite Hpriv.
    rewrite ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta.
    rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    rewrite Hold. cbn [csr_write_val].
    eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hx |].
    constructor.
Qed.

(** ** Factored [doCSR] cores for [scause] *)

Theorem doCSR_scause_write_core fallback s rd op (src wv : word64)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (H344 : @eq_vec 12 plain_scause_addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "344" 0)) = false)
    (H144 : @eq_vec 12 plain_scause_addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "144" 0)) = false)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result plain_scause_addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hwv : wv = csr_write_val op (Sail.zeros' 64) src)
    (Hlegal : Sail.legalize_cause
      (ST.register_lookup plain_scause_reg s) wv true = ST.returnM wv) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_scause_addr src (ST.Regidx rd) op ST.CSRWrite)
      s Sail.RETIRE_SUCCESS
      (sail_xwrite
        (ST.register_set plain_scause_reg wv s) rd
        (Sail.zeros' 64)) tr.
Proof.
  subst wv.
  destruct (Hcheck ST.CSRWrite) as [trc Hc].
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
  destruct (sail_write_scause_exact fallback s
    (csr_write_val op (Sail.zeros' 64) src) Hpriv Hlegal) as [trw Hw].
  destruct (sail_wX_bits_runs fallback
    (ST.register_set plain_scause_reg
      (csr_write_val op (Sail.zeros' 64) src) s) rd
    (Sail.zeros' 64)) as [trx Hx].
  exists (tr1 ++ trc ++ tr2 ++ trw ++ trx ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv.
  eapply sail_run_bind; [exact Hc |].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hp2 |].
  cbn beta iota zeta. rewrite Hpriv.
  rewrite ext_check_CSR_true, sail_not_true.
  cbn beta iota zeta.
  rewrite H344, H144.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  rewrite generic_neq_csrwrite_self, generic_eq_csrwrite_csrread.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |].
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hx |].
  constructor.
Qed.

Theorem doCSR_scause_readwrite_core fallback s rd op (src old wv : word64)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Hold : ST.register_lookup plain_scause_reg s = old)
    (H344 : @eq_vec 12 plain_scause_addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "344" 0)) = false)
    (H144 : @eq_vec 12 plain_scause_addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "144" 0)) = false)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result plain_scause_addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hread : exists tr, sail_run (with_registers fallback)
      (Sail.read_CSR plain_scause_addr) s
      (ST.register_lookup plain_scause_reg s) s tr)
    (Hwv : wv = csr_write_val op old src)
    (Hlegal : Sail.legalize_cause
      (ST.register_lookup plain_scause_reg s) wv true = ST.returnM wv) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_scause_addr src (ST.Regidx rd) op ST.CSRReadWrite)
      s Sail.RETIRE_SUCCESS
      (sail_xwrite
        (ST.register_set plain_scause_reg wv s) rd old) tr.
Proof.
  destruct op; subst wv.
  - (* CSRRW *)
    destruct (Hcheck ST.CSRReadWrite) as [trc Hc].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
    destruct Hread as [trr Hr].
    destruct (sail_write_scause_exact fallback s src Hpriv Hlegal)
      as [trw Hw].
    destruct (sail_wX_bits_runs fallback
      (ST.register_set plain_scause_reg src s) rd old) as [trx Hx].
    exists (tr1 ++ trc ++ tr2 ++ trr ++ trw ++ trx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp1 |].
    cbn beta iota zeta. rewrite Hpriv.
    eapply sail_run_bind; [exact Hc |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hp2 |].
    cbn beta iota zeta. rewrite Hpriv.
    rewrite ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta.
    rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    rewrite Hold. cbn [csr_write_val].
    eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hx |].
    constructor.
  - (* CSRRS *)
    destruct (Hcheck ST.CSRReadWrite) as [trc Hc].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
    destruct Hread as [trr Hr].
    destruct (sail_write_scause_exact fallback s (@or_vec 64 old src) Hpriv
      Hlegal) as [trw Hw].
    destruct (sail_wX_bits_runs fallback
      (ST.register_set plain_scause_reg (@or_vec 64 old src) s) rd old)
      as [trx Hx].
    exists (tr1 ++ trc ++ tr2 ++ trr ++ trw ++ trx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp1 |].
    cbn beta iota zeta. rewrite Hpriv.
    eapply sail_run_bind; [exact Hc |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hp2 |].
    cbn beta iota zeta. rewrite Hpriv.
    rewrite ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta.
    rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    rewrite Hold. cbn [csr_write_val].
    eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hx |].
    constructor.
  - (* CSRRC *)
    destruct (Hcheck ST.CSRReadWrite) as [trc Hc].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
    destruct Hread as [trr Hr].
    destruct (sail_write_scause_exact fallback s
      (@and_vec 64 old (@not_vec 64 src)) Hpriv Hlegal) as [trw Hw].
    destruct (sail_wX_bits_runs fallback
      (ST.register_set plain_scause_reg
        (@and_vec 64 old (@not_vec 64 src)) s) rd old) as [trx Hx].
    exists (tr1 ++ trc ++ tr2 ++ trr ++ trw ++ trx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp1 |].
    cbn beta iota zeta. rewrite Hpriv.
    eapply sail_run_bind; [exact Hc |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hp2 |].
    cbn beta iota zeta. rewrite Hpriv.
    rewrite ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta.
    rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    rewrite Hold. cbn [csr_write_val].
    eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hx |].
    constructor.
Qed.

(** ** CSRRW / CSRRS / CSRRC over [sepc] *)

Corollary doCSR_csrrw_sepc_machine fallback s rd (src : word64) (b : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Halign : epc_aligned (ST.register_lookup sail_misa_reg s)
      (ST.register_lookup plain_sepc_reg s))
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  let old := ST.register_lookup plain_sepc_reg s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_sepc_addr src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
       then sail_xwrite
         (ST.register_set plain_sepc_reg (legalize_epc src) s) rd
         (Sail.zeros' 64)
       else sail_xwrite
         (ST.register_set plain_sepc_reg (legalize_epc src) s) rd old) tr.
Proof.
  intros old.
  destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg) eqn:Hz.
  - cbn [Sail.csr_access_type].
    apply (doCSR_sepc_write_core fallback s rd ST.CSRRW src src Hpriv
      eq_vec_sepc_344 eq_vec_sepc_144
      (fun access => check_CSR_result_sepc_machine_all_runs fallback s
        access HS)
      eq_refl).
  - cbn [Sail.csr_access_type].
    apply (doCSR_sepc_readwrite_core fallback s rd ST.CSRRW src
      (ST.register_lookup plain_sepc_reg s) src Hpriv eq_refl
      eq_vec_sepc_344 eq_vec_sepc_144
      (fun access => check_CSR_result_sepc_machine_all_runs fallback s
        access HS)
      (sail_read_sepc_aligned_exact fallback s Hpriv Halign)
      eq_refl).
Qed.

Corollary doCSR_csrrs_sepc_machine fallback s rd (src : word64) (z : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Halign : epc_aligned (ST.register_lookup sail_misa_reg s)
      (ST.register_lookup plain_sepc_reg s))
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  let old := ST.register_lookup plain_sepc_reg s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_sepc_addr src (ST.Regidx rd) ST.CSRRS
        (Sail.csr_access_type ST.CSRRS
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd old
       else sail_xwrite
         (ST.register_set plain_sepc_reg
           (legalize_epc (bv_or old src)) s) rd old) tr.
Proof.
  intros old.
  destruct z.
  - assert (Hacc : Sail.csr_access_type ST.CSRRS
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true = ST.CSRRead)
      by reflexivity.
    rewrite Hacc. cbn.
    apply (doCSR_supervisor_read_core plain_sepc_addr ST.sepc fallback s rd
      ST.CSRRS src old Hpriv eq_refl eq_vec_sepc_344 eq_vec_sepc_144
      (fun access => check_CSR_result_sepc_machine_all_runs fallback s
        access HS)
      (sail_read_sepc_aligned_exact fallback s Hpriv Halign)).
  - assert (Hacc : Sail.csr_access_type ST.CSRRS
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) false =
        ST.CSRReadWrite) by reflexivity.
    rewrite Hacc. cbn.
    apply (doCSR_sepc_readwrite_core fallback s rd ST.CSRRS src old
      (bv_or old src) Hpriv eq_refl eq_vec_sepc_344 eq_vec_sepc_144
      (fun access => check_CSR_result_sepc_machine_all_runs fallback s
        access HS)
      (sail_read_sepc_aligned_exact fallback s Hpriv Halign)
      eq_refl).
Qed.

Corollary doCSR_csrrc_sepc_machine fallback s rd (src : word64) (z : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Halign : epc_aligned (ST.register_lookup sail_misa_reg s)
      (ST.register_lookup plain_sepc_reg s))
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  let old := ST.register_lookup plain_sepc_reg s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_sepc_addr src (ST.Regidx rd) ST.CSRRC
        (Sail.csr_access_type ST.CSRRC
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd old
       else sail_xwrite
         (ST.register_set plain_sepc_reg
           (legalize_epc (bv_and old (bv_not src))) s) rd old) tr.
Proof.
  intros old.
  destruct z.
  - assert (Hacc : Sail.csr_access_type ST.CSRRC
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true = ST.CSRRead)
      by reflexivity.
    rewrite Hacc. cbn.
    apply (doCSR_supervisor_read_core plain_sepc_addr ST.sepc fallback s rd
      ST.CSRRC src old Hpriv eq_refl eq_vec_sepc_344 eq_vec_sepc_144
      (fun access => check_CSR_result_sepc_machine_all_runs fallback s
        access HS)
      (sail_read_sepc_aligned_exact fallback s Hpriv Halign)).
  - assert (Hacc : Sail.csr_access_type ST.CSRRC
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) false =
        ST.CSRReadWrite) by reflexivity.
    rewrite Hacc. cbn.
    apply (doCSR_sepc_readwrite_core fallback s rd ST.CSRRC src old
      (bv_and old (bv_not src)) Hpriv eq_refl eq_vec_sepc_344
      eq_vec_sepc_144
      (fun access => check_CSR_result_sepc_machine_all_runs fallback s
        access HS)
      (sail_read_sepc_aligned_exact fallback s Hpriv Halign)
      eq_refl).
Qed.

(** ** CSRRW / CSRRS / CSRRC over [scause] *)

Corollary doCSR_csrrw_scause_machine fallback s rd (src : word64) (b : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr)
    (Hlegal : Sail.legalize_cause
      (ST.register_lookup plain_scause_reg s) src true = ST.returnM src) :
  let old := ST.register_lookup plain_scause_reg s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_scause_addr src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
       then sail_xwrite (ST.register_set plain_scause_reg src s) rd
         (Sail.zeros' 64)
       else sail_xwrite (ST.register_set plain_scause_reg src s) rd old) tr.
Proof.
  intros old.
  destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg) eqn:Hz.
  - cbn [Sail.csr_access_type].
    apply (doCSR_scause_write_core fallback s rd ST.CSRRW src src Hpriv
      eq_vec_scause_344 eq_vec_scause_144
      (fun access => check_CSR_result_scause_machine_all_runs fallback s
        access HS)
      eq_refl Hlegal).
  - cbn [Sail.csr_access_type].
    apply (doCSR_scause_readwrite_core fallback s rd ST.CSRRW src
      (ST.register_lookup plain_scause_reg s) src Hpriv eq_refl
      eq_vec_scause_344 eq_vec_scause_144
      (fun access => check_CSR_result_scause_machine_all_runs fallback s
        access HS)
      (sail_read_scause_exact fallback s Hpriv)
      eq_refl Hlegal).
Qed.

Corollary doCSR_csrrs_scause_machine fallback s rd (src : word64) (z : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr)
    (Hlegal : z = false -> Sail.legalize_cause
      (ST.register_lookup plain_scause_reg s)
      (bv_or (ST.register_lookup plain_scause_reg s) src) true =
      ST.returnM (bv_or (ST.register_lookup plain_scause_reg s) src)) :
  let old := ST.register_lookup plain_scause_reg s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_scause_addr src (ST.Regidx rd) ST.CSRRS
        (Sail.csr_access_type ST.CSRRS
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd old
       else sail_xwrite
         (ST.register_set plain_scause_reg (bv_or old src) s) rd old) tr.
Proof.
  intros old.
  destruct z.
  - assert (Hacc : Sail.csr_access_type ST.CSRRS
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true = ST.CSRRead)
      by reflexivity.
    rewrite Hacc. cbn.
    apply (doCSR_supervisor_read_core plain_scause_addr ST.scause fallback s rd
      ST.CSRRS src old Hpriv eq_refl eq_vec_scause_344 eq_vec_scause_144
      (fun access => check_CSR_result_scause_machine_all_runs fallback s
        access HS)
      (sail_read_scause_exact fallback s Hpriv)).
  - assert (Hacc : Sail.csr_access_type ST.CSRRS
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) false =
        ST.CSRReadWrite) by reflexivity.
    rewrite Hacc. cbn.
    apply (doCSR_scause_readwrite_core fallback s rd ST.CSRRS src old
      (bv_or old src) Hpriv eq_refl eq_vec_scause_344 eq_vec_scause_144
      (fun access => check_CSR_result_scause_machine_all_runs fallback s
        access HS)
      (sail_read_scause_exact fallback s Hpriv)
      eq_refl (Hlegal eq_refl)).
Qed.

Corollary doCSR_csrrc_scause_machine fallback s rd (src : word64) (z : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr)
    (Hlegal : z = false -> Sail.legalize_cause
      (ST.register_lookup plain_scause_reg s)
      (bv_and (ST.register_lookup plain_scause_reg s) (bv_not src)) true =
      ST.returnM (bv_and (ST.register_lookup plain_scause_reg s) (bv_not src))) :
  let old := ST.register_lookup plain_scause_reg s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_scause_addr src (ST.Regidx rd) ST.CSRRC
        (Sail.csr_access_type ST.CSRRC
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd old
       else sail_xwrite
         (ST.register_set plain_scause_reg
           (bv_and old (bv_not src)) s) rd old) tr.
Proof.
  intros old.
  destruct z.
  - assert (Hacc : Sail.csr_access_type ST.CSRRC
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true = ST.CSRRead)
      by reflexivity.
    rewrite Hacc. cbn.
    apply (doCSR_supervisor_read_core plain_scause_addr ST.scause fallback s rd
      ST.CSRRC src old Hpriv eq_refl eq_vec_scause_344 eq_vec_scause_144
      (fun access => check_CSR_result_scause_machine_all_runs fallback s
        access HS)
      (sail_read_scause_exact fallback s Hpriv)).
  - assert (Hacc : Sail.csr_access_type ST.CSRRC
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) false =
        ST.CSRReadWrite) by reflexivity.
    rewrite Hacc. cbn.
    apply (doCSR_scause_readwrite_core fallback s rd ST.CSRRC src old
      (bv_and old (bv_not src)) Hpriv eq_refl eq_vec_scause_344
      eq_vec_scause_144
      (fun access => check_CSR_result_scause_machine_all_runs fallback s
        access HS)
      (sail_read_scause_exact fallback s Hpriv)
      eq_refl (Hlegal eq_refl)).
Qed.

(** ** [R_supervisor_csrs] after the machine CSRRW body *)

Lemma R_sc_sepc_write_xwrite cs cs' s v rd w :
  R_supervisor_csrs cs s ->
  csr_write cs PrivM plain_sepc_addr v = Some cs' ->
  ST.register_lookup plain_sepc_reg
    (sail_xwrite
      (ST.register_set plain_sepc_reg (legalize_epc v) s) rd w) =
    csr_sepc cs'.
Proof.
  intros H Hw.
  exact (R_sc_sepc cs' _
    (R_supervisor_csrs_xwrite cs'
      (ST.register_set plain_sepc_reg (legalize_epc v) s) rd w
      (R_supervisor_csrs_sepc_write cs cs' s v H Hw))).
Qed.

Lemma R_sc_scause_write_xwrite cs cs' s v rd w :
  R_supervisor_csrs cs s ->
  scause_write_value cs v = v ->
  csr_write cs PrivM plain_scause_addr v = Some cs' ->
  ST.register_lookup plain_scause_reg
    (sail_xwrite (ST.register_set plain_scause_reg v s) rd w) =
    csr_scause cs'.
Proof.
  intros H Hsource Hw.
  exact (R_sc_scause cs' _
    (R_supervisor_csrs_xwrite cs'
      (ST.register_set plain_scause_reg v s) rd w
      (R_supervisor_csrs_scause_write cs cs' s v H Hsource Hw))).
Qed.

Theorem doCSR_csrrw_sepc_agrees s cs cs' rd (src : word64) b
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Halign : epc_aligned (ST.register_lookup sail_misa_reg s)
      (ST.register_lookup plain_sepc_reg s))
    (HS : exists tr, sail_run (with_registers reject_effects)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr)
    (Hrel : R_supervisor_csrs cs s)
    (Hwrite : csr_write cs PrivM plain_sepc_addr src = Some cs') :
  exists s_body tr,
    sail_run (with_registers reject_effects)
      (Sail.doCSR plain_sepc_addr src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS s_body tr /\
    s_body =
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
       then sail_xwrite
         (ST.register_set plain_sepc_reg (legalize_epc src) s) rd
         (Sail.zeros' 64)
       else sail_xwrite
         (ST.register_set plain_sepc_reg (legalize_epc src) s) rd
         (ST.register_lookup plain_sepc_reg s)) /\
    R_supervisor_csrs cs' s_body /\
    ST.register_lookup plain_sepc_reg s_body = csr_sepc cs'.
Proof.
  destruct (doCSR_csrrw_sepc_machine reject_effects s rd src b Hpriv Halign HS)
    as [tr Hrun].
  exists (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
          then sail_xwrite
            (ST.register_set plain_sepc_reg (legalize_epc src) s) rd
            (Sail.zeros' 64)
          else sail_xwrite
            (ST.register_set plain_sepc_reg (legalize_epc src) s) rd
            (ST.register_lookup plain_sepc_reg s)), tr.
  split; [exact Hrun |]. split; [reflexivity |].
  destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg) eqn:Hz.
  - split.
    + apply R_supervisor_csrs_xwrite.
      apply (R_supervisor_csrs_sepc_write cs cs' s src Hrel Hwrite).
    + apply (R_sc_sepc_write_xwrite cs cs' s src rd (Sail.zeros' 64));
        assumption.
  - split.
    + apply R_supervisor_csrs_xwrite.
      apply (R_supervisor_csrs_sepc_write cs cs' s src Hrel Hwrite).
    + apply (R_sc_sepc_write_xwrite cs cs' s src rd
        (ST.register_lookup plain_sepc_reg s)); assumption.
Qed.

Theorem doCSR_csrrw_scause_agrees s cs cs' rd (src : word64) b
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (HS : exists tr, sail_run (with_registers reject_effects)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr)
    (Hlegal : Sail.legalize_cause
      (ST.register_lookup plain_scause_reg s) src true = ST.returnM src)
    (Hsource : scause_write_value cs src = src)
    (Hrel : R_supervisor_csrs cs s)
    (Hwrite : csr_write cs PrivM plain_scause_addr src = Some cs') :
  exists s_body tr,
    sail_run (with_registers reject_effects)
      (Sail.doCSR plain_scause_addr src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS s_body tr /\
    s_body =
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
       then sail_xwrite (ST.register_set plain_scause_reg src s) rd
         (Sail.zeros' 64)
       else sail_xwrite (ST.register_set plain_scause_reg src s) rd
         (ST.register_lookup plain_scause_reg s)) /\
    R_supervisor_csrs cs' s_body /\
    ST.register_lookup plain_scause_reg s_body = csr_scause cs'.
Proof.
  destruct (doCSR_csrrw_scause_machine reject_effects s rd src b Hpriv HS
    Hlegal) as [tr Hrun].
  exists (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
          then sail_xwrite (ST.register_set plain_scause_reg src s) rd
            (Sail.zeros' 64)
          else sail_xwrite (ST.register_set plain_scause_reg src s) rd
            (ST.register_lookup plain_scause_reg s)), tr.
  split; [exact Hrun |]. split; [reflexivity |].
  destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg) eqn:Hz.
  - split.
    + apply R_supervisor_csrs_xwrite.
      apply (R_supervisor_csrs_scause_write cs cs' s src Hrel Hsource Hwrite).
    + apply (R_sc_scause_write_xwrite cs cs' s src rd (Sail.zeros' 64));
        [exact Hrel | exact Hsource | exact Hwrite].
  - split.
    + apply R_supervisor_csrs_xwrite.
      apply (R_supervisor_csrs_scause_write cs cs' s src Hrel Hsource Hwrite).
    + apply (R_sc_scause_write_xwrite cs cs' s src rd
        (ST.register_lookup plain_scause_reg s));
      [exact Hrel | exact Hsource | exact Hwrite].
Qed.
