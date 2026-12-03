(** * Supervisor CSR equivalence: [sscratch] and [stval]

    This file covers the first manageable slice of the supervisor-CSR queue
    entry: plain reads/writes of [sscratch] (0x140) and [stval] (0x143), the
    supervisor-CSR framing of [R_supervisor_csrs], and a factored [doCSR]
    development for both addresses.

    The [read_CSR] / [write_CSR] exact runs for these addresses are instances
    of the standard plain-CSR pattern.  They are repeated locally (rather than
    imported from the unbuilt [CsrEquiv_General.v] experiment) so that this
    file only depends on files in [_CoqProject.proofs]; here we also add:

    - agreement with the handwritten [csr_read] / [csr_write];
    - the [R_supervisor_csrs] update for an [sscratch] write;
    - the CSR access-check run.  For these supervisor CSRs Sail's
      [is_CSR_accessible] is exactly [currentlyEnabled Ext_S], so the public
      [doCSR] theorems take a concrete successful run of that check.  The
      extension query is not assumed to be a pure return: [Ext_S_true_runs_sup]
      below builds it from the real [misa.S] bit, matching the pattern used in
      [IrqEquivTimerProfile.v];
    - factored [doCSR] cores (write / read-write / read) and the
      CSRRW/CSRRS/CSRRC machine theorems, parameterized over the address and
      its register, then instantiated for [sscratch] and [stval].

    The only environmental assumption on the factored [doCSR] theorems is the
    successful access-check run [HS]; no state is changed by that check. *)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailWordOps XRegBridge ClockBridge SailPostlude
  CsrEquiv_PlainRw SailIrqUpdate HartStateEquiv.

Import ListNotations.
Open Scope Z_scope.

Local Instance csr_regidx_eq_dec : EqDecision ST.regidx := ST.Decidable_eq_regidx.
Local Instance csr_access_eq_dec : EqDecision ST.CSRAccessType :=
  ST.Decidable_eq_CSRAccessType.

(** ** Plain supervisor CSR addresses and exact runs

    These are the [sscratch] / [stval] instances of the generic plain-CSR
    family.  They are repeated here so that this file has no dependency on
    the unbuilt [CsrEquiv_General.v] experiment. *)

Definition plain_sscratch_addr : mword 12 := Z_to_bv 12 0x140.
Definition plain_sscratch_reg : ST.register := ST.R_bitvector_64 ST.sscratch.

Definition plain_stval_addr : mword 12 := Z_to_bv 12 0x143.
Definition plain_stval_reg : ST.register := ST.R_bitvector_64 ST.stval.

Lemma privLevel_is_virtual_machine :
  Sail.privLevel_is_virtual ST.Machine = false.
Proof. vm_compute. reflexivity. Qed.

Lemma sail_read_sscratch_exact fallback s :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR plain_sscratch_addr) s
    (ST.register_lookup plain_sscratch_reg s) s tr.
Proof.
  intro Hpriv.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
      if Sail.privLevel_is_virtual p
      then ST.Defs.read_reg (ST.R_bitvector_64 ST.vsscratch)
      else ST.Defs.read_reg plain_sscratch_reg)) s
      (ST.register_lookup plain_sscratch_reg s) s tr).
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s plain_sscratch_reg) as [tr2 Hp2].
  exists (tr1 ++ tr2)%list.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv, privLevel_is_virtual_machine.
  cbn beta iota zeta. exact Hp2.
Qed.

Lemma sail_write_sscratch_exact fallback s (v : word64) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR plain_sscratch_addr v) s
    (@Values.Ok word64 unit v)
    (ST.register_set plain_sscratch_reg v s) tr.
Proof.
  intro Hpriv.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
      if Sail.privLevel_is_virtual p then
        ST.Defs.bind (ST.Defs.write_reg (ST.R_bitvector_64 ST.vsscratch) v)
          (fun _ => ST.Defs.bind
            (ST.Defs.read_reg (ST.R_bitvector_64 ST.vsscratch))
            (fun w => ST.returnM (@Values.Ok word64 unit w)))
      else
        ST.Defs.bind (ST.Defs.write_reg plain_sscratch_reg v)
          (fun _ => ST.Defs.bind (ST.Defs.read_reg plain_sscratch_reg)
            (fun w => ST.returnM (@Values.Ok word64 unit w))))) s
      (@Values.Ok word64 unit v)
      (ST.register_set plain_sscratch_reg v s) tr).
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (write_reg_runs fallback s plain_sscratch_reg v) as [tw Hw].
  destruct (sail_read_reg_runs fallback (ST.register_set plain_sscratch_reg v s)
    plain_sscratch_reg) as [tr2 Hr].
  exists (tr1 ++ tw ++ tr2 ++ [])%list.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv, privLevel_is_virtual_machine.
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |].
  cbn beta iota zeta. rewrite register_lookup_set_same in Hr.
  eapply sail_run_bind; [exact Hr |].
  constructor.
Qed.

Lemma sail_read_stval_exact fallback s :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR plain_stval_addr) s
    (ST.register_lookup plain_stval_reg s) s tr.
Proof.
  intro Hpriv.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
      if Sail.privLevel_is_virtual p
      then ST.Defs.read_reg (ST.R_bitvector_64 ST.vstval)
      else ST.Defs.read_reg plain_stval_reg)) s
      (ST.register_lookup plain_stval_reg s) s tr).
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s plain_stval_reg) as [tr2 Hp2].
  exists (tr1 ++ tr2)%list.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv, privLevel_is_virtual_machine.
  cbn beta iota zeta. exact Hp2.
Qed.

Lemma sail_write_stval_exact fallback s (v : word64) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR plain_stval_addr v) s
    (@Values.Ok word64 unit v)
    (ST.register_set plain_stval_reg v s) tr.
Proof.
  intro Hpriv.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
      if Sail.privLevel_is_virtual p then
        ST.Defs.bind (ST.Defs.write_reg (ST.R_bitvector_64 ST.vstval) v)
          (fun _ => ST.Defs.bind
            (ST.Defs.read_reg (ST.R_bitvector_64 ST.vstval))
            (fun w => ST.returnM (@Values.Ok word64 unit w)))
      else
        ST.Defs.bind (ST.Defs.write_reg plain_stval_reg v)
          (fun _ => ST.Defs.bind (ST.Defs.read_reg plain_stval_reg)
            (fun w => ST.returnM (@Values.Ok word64 unit w))))) s
      (@Values.Ok word64 unit v)
      (ST.register_set plain_stval_reg v s) tr).
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (write_reg_runs fallback s plain_stval_reg v) as [tw Hw].
  destruct (sail_read_reg_runs fallback (ST.register_set plain_stval_reg v s)
    plain_stval_reg) as [tr2 Hr].
  exists (tr1 ++ tw ++ tr2 ++ [])%list.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv, privLevel_is_virtual_machine.
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |].
  cbn beta iota zeta. rewrite register_lookup_set_same in Hr.
  eapply sail_run_bind; [exact Hr |].
  constructor.
Qed.

Definition sail_misa_reg_sup : ST.register := ST.R_bitvector_64 ST.misa.

(** ** The real [Ext_S] extension query from [misa.S]

    Copied from the proven pattern in [IrqEquivTimerProfile.v]: the query
    reads [misa] and then checks the S bit; it is not replaced by a pure
    [returnM true]. *)

Lemma assert_true_run_sup {S} (handle : effect_handler_on S) (s : S) :
  sail_run handle
    (ST.Defs.assert_exp' (E:=ST.exception) true "recursion limit reached")
    s (@eq_refl bool true) s [].
Proof. cbn. econstructor. Qed.

Lemma Ext_S_true_runs_sup fallback s M
    (Hmisa : ST.register_lookup sail_misa_reg_sup s = M)
    (HS : @eq_vec 1 (Sail._get_Misa_S M) ('b"1") = true) :
  exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr.
Proof.
  unfold Sail.currentlyEnabled. cbn. eexists.
  eapply SailRunNext with (v := ST.register_lookup sail_misa_reg_sup s)
    (s1 := s).
  - cbn [with_registers]. reflexivity.
  - cbn beta. rewrite Hmisa.
    assert (Heq : @eq_vec 1 (Sail._get_Misa_S M)
        (MachineWord.N_to_word 1 (1 + 0)) = true) by exact HS.
    rewrite Heq. cbn beta iota.
    replace (1 - 1 >=? 0) with true by (vm_compute; reflexivity).
    eapply sail_run_bind with (v := @eq_refl bool true) (s1 := s) (tr1 := []).
    + apply assert_true_run_sup.
    + apply SailRunRet.
Qed.

(** ** Access-check runs for [sscratch] and [stval]

    For both addresses the generated [check_CSR] reduces to the [Ext_S]
    query followed by the identity on the resulting boolean.  The equalities
    below are entirely concrete apart from that one query. *)

Lemma check_CSR_sscratch_machine_read :
  Sail.check_CSR plain_sscratch_addr ST.Machine ST.CSRRead =
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S)
    (fun b => if b then ST.returnM true else ST.returnM false).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_sscratch_machine_write :
  Sail.check_CSR plain_sscratch_addr ST.Machine ST.CSRWrite =
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S)
    (fun b => if b then ST.returnM true else ST.returnM false).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_sscratch_machine_rw :
  Sail.check_CSR plain_sscratch_addr ST.Machine ST.CSRReadWrite =
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S)
    (fun b => if b then ST.returnM true else ST.returnM false).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_stval_machine_read :
  Sail.check_CSR plain_stval_addr ST.Machine ST.CSRRead =
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S)
    (fun b => if b then ST.returnM true else ST.returnM false).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_stval_machine_write :
  Sail.check_CSR plain_stval_addr ST.Machine ST.CSRWrite =
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S)
    (fun b => if b then ST.returnM true else ST.returnM false).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_stval_machine_rw :
  Sail.check_CSR plain_stval_addr ST.Machine ST.CSRReadWrite =
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S)
    (fun b => if b then ST.returnM true else ST.returnM false).
Proof. vm_compute. reflexivity. Qed.

Ltac check_CSR_result_run_from_Ext_S HS check_eq :=
  destruct HS as [trS Hsr];
  eexists;
  unfold Sail.check_CSR_result;
  rewrite (check_eq);
  eapply sail_run_bind;
  [ eapply sail_run_bind; [ exact Hsr | cbn beta iota zeta; constructor ]
  | cbn beta iota zeta; constructor ].

Lemma check_CSR_result_sscratch_machine_read_runs fallback s
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result plain_sscratch_addr ST.Machine ST.CSRRead)
    s (ST.CSR_Check_OK tt) s tr.
Proof. check_CSR_result_run_from_Ext_S HS check_CSR_sscratch_machine_read. Qed.

Lemma check_CSR_result_sscratch_machine_write_runs fallback s
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result plain_sscratch_addr ST.Machine ST.CSRWrite)
    s (ST.CSR_Check_OK tt) s tr.
Proof. check_CSR_result_run_from_Ext_S HS check_CSR_sscratch_machine_write. Qed.

Lemma check_CSR_result_sscratch_machine_rw_runs fallback s
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result plain_sscratch_addr ST.Machine ST.CSRReadWrite)
    s (ST.CSR_Check_OK tt) s tr.
Proof. check_CSR_result_run_from_Ext_S HS check_CSR_sscratch_machine_rw. Qed.

Lemma check_CSR_result_stval_machine_read_runs fallback s
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result plain_stval_addr ST.Machine ST.CSRRead)
    s (ST.CSR_Check_OK tt) s tr.
Proof. check_CSR_result_run_from_Ext_S HS check_CSR_stval_machine_read. Qed.

Lemma check_CSR_result_stval_machine_write_runs fallback s
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result plain_stval_addr ST.Machine ST.CSRWrite)
    s (ST.CSR_Check_OK tt) s tr.
Proof. check_CSR_result_run_from_Ext_S HS check_CSR_stval_machine_write. Qed.

Lemma check_CSR_result_stval_machine_rw_runs fallback s
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result plain_stval_addr ST.Machine ST.CSRReadWrite)
    s (ST.CSR_Check_OK tt) s tr.
Proof. check_CSR_result_run_from_Ext_S HS check_CSR_stval_machine_rw. Qed.

Lemma check_CSR_result_sscratch_machine_all_runs fallback s access
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result plain_sscratch_addr ST.Machine access)
    s (ST.CSR_Check_OK tt) s tr.
Proof.
  destruct access.
  - apply check_CSR_result_sscratch_machine_read_runs. exact HS.
  - apply check_CSR_result_sscratch_machine_write_runs. exact HS.
  - apply check_CSR_result_sscratch_machine_rw_runs. exact HS.
Qed.

Lemma check_CSR_result_stval_machine_all_runs fallback s access
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result plain_stval_addr ST.Machine access)
    s (ST.CSR_Check_OK tt) s tr.
Proof.
  destruct access.
  - apply check_CSR_result_stval_machine_read_runs. exact HS.
  - apply check_CSR_result_stval_machine_write_runs. exact HS.
  - apply check_CSR_result_stval_machine_rw_runs. exact HS.
Qed.

(** ** Agreement with the handwritten [csr_read] / [csr_write] *)

Lemma csr_read_sscratch_machine cfg cs irqs mtime :
  csr_read cfg cs PrivM irqs mtime plain_sscratch_addr =
  Some (csr_sscratch cs).
Proof. vm_compute. reflexivity. Qed.

Theorem sail_read_sscratch_agrees cfg cs irqs mtime s :
  R_supervisor_csrs cs s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR plain_sscratch_addr) s (csr_sscratch cs) s tr /\
  csr_read cfg cs PrivM irqs mtime plain_sscratch_addr =
    Some (csr_sscratch cs).
Proof.
  intros Hrel Hpriv.
  destruct (sail_read_sscratch_exact reject_effects s Hpriv) as [tr Hrun].
  exists tr. split; [|apply csr_read_sscratch_machine].
  unfold plain_sscratch_reg in Hrun.
  now rewrite (R_sc_sscratch cs s Hrel) in Hrun.
Qed.

Lemma csr_write_sscratch_value cs cs' v :
  csr_write cs PrivM plain_sscratch_addr v = Some cs' ->
  csr_sscratch cs' = v.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_sscratch_preserves_stvec cs cs' v :
  csr_write cs PrivM plain_sscratch_addr v = Some cs' ->
  csr_stvec cs' = csr_stvec cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_sscratch_preserves_sepc cs cs' v :
  csr_write cs PrivM plain_sscratch_addr v = Some cs' ->
  csr_sepc cs' = csr_sepc cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_sscratch_preserves_scause cs cs' v :
  csr_write cs PrivM plain_sscratch_addr v = Some cs' ->
  csr_scause cs' = csr_scause cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_sscratch_preserves_stval cs cs' v :
  csr_write cs PrivM plain_sscratch_addr v = Some cs' ->
  csr_stval cs' = csr_stval cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_sscratch_preserves_satp cs cs' v :
  csr_write cs PrivM plain_sscratch_addr v = Some cs' ->
  csr_satp cs' = csr_satp cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_sscratch_preserves_scounteren cs cs' v :
  csr_write cs PrivM plain_sscratch_addr v = Some cs' ->
  csr_scounteren cs' = csr_scounteren cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_sscratch_preserves_senvcfg cs cs' v :
  csr_write cs PrivM plain_sscratch_addr v = Some cs' ->
  csr_senvcfg cs' = csr_senvcfg cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_sscratch_preserves_stimecmp cs cs' v :
  csr_write cs PrivM plain_sscratch_addr v = Some cs' ->
  csr_stimecmp cs' = csr_stimecmp cs.
Proof. intro H. inversion H. reflexivity. Qed.

(** Register-number facts for the [sscratch] frame. *)

Lemma sscratch_num_eq : ST.num_of_register_bitvector_64 ST.sscratch = 74.
Proof. reflexivity. Qed.

Lemma stvec_num_eq : ST.num_of_register_bitvector_64 ST.stvec = 73.
Proof. reflexivity. Qed.

Lemma sepc_num_eq : ST.num_of_register_bitvector_64 ST.sepc = 75.
Proof. reflexivity. Qed.

Lemma scause_num_eq : ST.num_of_register_bitvector_64 ST.scause = 76.
Proof. reflexivity. Qed.

Lemma stval_num_eq : ST.num_of_register_bitvector_64 ST.stval = 77.
Proof. reflexivity. Qed.

Lemma satp_num_eq : ST.num_of_register_bitvector_64 ST.satp = 79.
Proof. reflexivity. Qed.

Lemma senvcfg_num_eq : ST.num_of_register_bitvector_64 ST.senvcfg = 12.
Proof. reflexivity. Qed.

Lemma stimecmp_num_eq : ST.num_of_register_bitvector_64 ST.stimecmp = 81.
Proof. reflexivity. Qed.

Lemma R_supervisor_csrs_sscratch_write cs cs' s v :
  R_supervisor_csrs cs s ->
  csr_write cs PrivM plain_sscratch_addr v = Some cs' ->
  R_supervisor_csrs cs' (ST.register_set plain_sscratch_reg v s).
Proof.
  intros H Hw.
  destruct H as [Hstvec Hss Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg
    Hstimecmp].
  constructor.
  - unfold plain_sscratch_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_sscratch_preserves_stvec cs cs' v Hw). exact Hstvec.
    + apply register_bitvector_64_beq_false. rewrite stvec_num_eq, sscratch_num_eq. lia.
  - unfold plain_sscratch_reg. rewrite register_lookup_set_same.
    symmetry. exact (csr_write_sscratch_value cs cs' v Hw).
  - unfold plain_sscratch_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_sscratch_preserves_sepc cs cs' v Hw). exact Hsepc.
    + apply register_bitvector_64_beq_false. rewrite sepc_num_eq, sscratch_num_eq. lia.
  - unfold plain_sscratch_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_sscratch_preserves_scause cs cs' v Hw). exact Hscause.
    + apply register_bitvector_64_beq_false. rewrite scause_num_eq, sscratch_num_eq. lia.
  - unfold plain_sscratch_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_sscratch_preserves_stval cs cs' v Hw). exact Hstval.
    + apply register_bitvector_64_beq_false. rewrite stval_num_eq, sscratch_num_eq. lia.
  - unfold plain_sscratch_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_sscratch_preserves_satp cs cs' v Hw). exact Hsatp.
    + apply register_bitvector_64_beq_false. rewrite satp_num_eq, sscratch_num_eq. lia.
  - unfold plain_sscratch_reg. rewrite register_lookup_set_other by reflexivity.
    rewrite (csr_write_sscratch_preserves_scounteren cs cs' v Hw). exact Hscounteren.
  - unfold plain_sscratch_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_sscratch_preserves_senvcfg cs cs' v Hw). exact Hsenvcfg.
    + apply register_bitvector_64_beq_false. rewrite senvcfg_num_eq, sscratch_num_eq. lia.
  - unfold plain_sscratch_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_sscratch_preserves_stimecmp cs cs' v Hw). exact Hstimecmp.
    + apply register_bitvector_64_beq_false. rewrite stimecmp_num_eq, sscratch_num_eq. lia.
Qed.

Theorem sail_write_sscratch_agrees s cs cs' v :
  R_supervisor_csrs cs s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  csr_write cs PrivM plain_sscratch_addr v = Some cs' ->
  exists tr,
    sail_run (with_registers reject_effects)
      (Sail.write_CSR plain_sscratch_addr v) s
      (@Values.Ok word64 unit v) (ST.register_set plain_sscratch_reg v s) tr /\
    R_supervisor_csrs cs' (ST.register_set plain_sscratch_reg v s) /\
    ST.register_lookup plain_sscratch_reg
      (ST.register_set plain_sscratch_reg v s) = csr_sscratch cs'.
Proof.
  intros Hrel Hpriv Hwrite.
  destruct (sail_write_sscratch_exact reject_effects s v Hpriv) as [tr Hrun].
  exists tr. split; [exact Hrun |]. split.
  - apply (R_supervisor_csrs_sscratch_write cs cs' s v); assumption.
  - rewrite register_lookup_set_same.
    symmetry. exact (csr_write_sscratch_value cs cs' v Hwrite).
Qed.

Lemma csr_read_stval_machine cfg cs irqs mtime :
  csr_read cfg cs PrivM irqs mtime plain_stval_addr =
  Some (csr_stval cs).
Proof. vm_compute. reflexivity. Qed.

Theorem sail_read_stval_agrees cfg cs irqs mtime s :
  R_supervisor_csrs cs s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR plain_stval_addr) s (csr_stval cs) s tr /\
  csr_read cfg cs PrivM irqs mtime plain_stval_addr = Some (csr_stval cs).
Proof.
  intros Hrel Hpriv.
  destruct (sail_read_stval_exact reject_effects s Hpriv) as [tr Hrun].
  exists tr. split; [|apply csr_read_stval_machine].
  unfold plain_stval_reg in Hrun.
  now rewrite (R_sc_stval cs s Hrel) in Hrun.
Qed.

(** ** The address-specific [doCSR] branch tests

    [doCSR] special-cases 0x344 and 0x144 after the CSR read; both addresses
    in this file are distinct from those. *)

Lemma eq_vec_sscratch_344 :
  @eq_vec 12 plain_sscratch_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12)
       (HexString.Raw.to_N "344" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma eq_vec_sscratch_144 :
  @eq_vec 12 plain_sscratch_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12)
       (HexString.Raw.to_N "144" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma eq_vec_stval_344 :
  @eq_vec 12 plain_stval_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12)
       (HexString.Raw.to_N "344" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma eq_vec_stval_144 :
  @eq_vec 12 plain_stval_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12)
       (HexString.Raw.to_N "144" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

(** ** Factored [doCSR] cores, parameterized by address and register *)

Theorem doCSR_supervisor_write_core addr (reg : ST.register_bitvector_64) fallback s rd op (src : word64)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (H344 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "344" 0)) = false)
    (H144 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "144" 0)) = false)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hread : exists tr, sail_run (with_registers fallback)
      (Sail.read_CSR addr) s (ST.register_lookup (ST.R_bitvector_64 reg) s) s tr)
    (Hwrite : forall v : word64,
      exists tr, sail_run (with_registers fallback)
        (Sail.write_CSR addr v) s (@Values.Ok word64 unit v)
        (ST.register_set (ST.R_bitvector_64 reg) v s) tr) :
  let wv := csr_write_val op (Sail.zeros' 64) src in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR addr src (ST.Regidx rd) op ST.CSRWrite)
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (ST.register_set (ST.R_bitvector_64 reg) wv s) rd (Sail.zeros' 64)) tr.
Proof.
  intros wv.
  destruct (Hcheck ST.CSRWrite) as [trc Hc].
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
  destruct (Hwrite wv) as [trw Hw].
  destruct (sail_wX_bits_runs fallback (ST.register_set (ST.R_bitvector_64 reg) wv s) rd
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

Theorem doCSR_supervisor_readwrite_core addr (reg : ST.register_bitvector_64) fallback s rd op
    (src old : word64)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Hold : ST.register_lookup (ST.R_bitvector_64 reg) s = old)
    (H344 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "344" 0)) = false)
    (H144 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "144" 0)) = false)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hread : exists tr, sail_run (with_registers fallback)
      (Sail.read_CSR addr) s (ST.register_lookup (ST.R_bitvector_64 reg) s) s tr)
    (Hwrite : forall v : word64,
      exists tr, sail_run (with_registers fallback)
        (Sail.write_CSR addr v) s (@Values.Ok word64 unit v)
        (ST.register_set (ST.R_bitvector_64 reg) v s) tr) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR addr src (ST.Regidx rd) op ST.CSRReadWrite)
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (ST.register_set (ST.R_bitvector_64 reg) (csr_write_val op old src) s) rd old)
      tr.
Proof.
  destruct op.
  - (* CSRRW *)
    destruct (Hcheck ST.CSRReadWrite) as [trc Hc].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
    destruct Hread as [trr Hr].
    destruct (Hwrite src) as [trw Hw].
    destruct (sail_wX_bits_runs fallback (ST.register_set (ST.R_bitvector_64 reg) src s) rd old)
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
    destruct (Hwrite (@or_vec 64 old src)) as [trw Hw].
    destruct (sail_wX_bits_runs fallback
      (ST.register_set (ST.R_bitvector_64 reg) (@or_vec 64 old src) s) rd old) as [trx Hx].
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
    destruct (Hwrite (@and_vec 64 old (@not_vec 64 src))) as [trw Hw].
    destruct (sail_wX_bits_runs fallback
      (ST.register_set (ST.R_bitvector_64 reg) (@and_vec 64 old (@not_vec 64 src)) s) rd old)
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

Theorem doCSR_supervisor_read_core addr (reg : ST.register_bitvector_64) fallback s rd op
    (src old : word64)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Hold : ST.register_lookup (ST.R_bitvector_64 reg) s = old)
    (H344 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "344" 0)) = false)
    (H144 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "144" 0)) = false)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hread : exists tr, sail_run (with_registers fallback)
      (Sail.read_CSR addr) s (ST.register_lookup (ST.R_bitvector_64 reg) s) s tr) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR addr src (ST.Regidx rd) op ST.CSRRead)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd old) tr.
Proof.
  destruct (Hcheck ST.CSRRead) as [trc Hc].
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
  destruct Hread as [trr Hr].
  destruct (sail_wX_bits_runs fallback s rd old) as [trw Hw].
  exists (tr1 ++ trc ++ tr2 ++ trr ++ trw ++ [])%list.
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
  rewrite Hold.
  eapply sail_run_bind; [exact Hw |].
  constructor.
Qed.

(** ** CSRRW / CSRRS / CSRRC over a factored supervisor CSR *)

Theorem doCSR_csrrw_supervisor_machine addr (reg : ST.register_bitvector_64) fallback s rd
    (src : word64) (b : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (H344 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "344" 0)) = false)
    (H144 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "144" 0)) = false)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hread : exists tr, sail_run (with_registers fallback)
      (Sail.read_CSR addr) s (ST.register_lookup (ST.R_bitvector_64 reg) s) s tr)
    (Hwrite : forall v : word64,
      exists tr, sail_run (with_registers fallback)
        (Sail.write_CSR addr v) s (@Values.Ok word64 unit v)
        (ST.register_set (ST.R_bitvector_64 reg) v s) tr) :
  let old := ST.register_lookup (ST.R_bitvector_64 reg) s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR addr src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
       then sail_xwrite (ST.register_set (ST.R_bitvector_64 reg) src s) rd (Sail.zeros' 64)
       else sail_xwrite (ST.register_set (ST.R_bitvector_64 reg) src s) rd old) tr.
Proof.
  intros old.
  destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg) eqn:Hz.
  - cbn [Sail.csr_access_type].
    destruct (doCSR_supervisor_write_core addr reg fallback s rd ST.CSRRW src
      Hpriv H344 H144 Hcheck Hread Hwrite) as [tr H].
    exists tr. cbn [csr_write_val]. exact H.
  - cbn [Sail.csr_access_type].
    destruct (doCSR_supervisor_readwrite_core addr reg fallback s rd ST.CSRRW
      src (ST.register_lookup (ST.R_bitvector_64 reg) s) Hpriv eq_refl H344 H144 Hcheck Hread
      Hwrite) as [tr H].
    exists tr. cbn [csr_write_val]. exact H.
Qed.

Theorem doCSR_csrrs_supervisor_machine addr (reg : ST.register_bitvector_64) fallback s rd
    (src : word64) (z : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (H344 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "344" 0)) = false)
    (H144 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "144" 0)) = false)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hread : exists tr, sail_run (with_registers fallback)
      (Sail.read_CSR addr) s (ST.register_lookup (ST.R_bitvector_64 reg) s) s tr)
    (Hwrite : forall v : word64,
      exists tr, sail_run (with_registers fallback)
        (Sail.write_CSR addr v) s (@Values.Ok word64 unit v)
        (ST.register_set (ST.R_bitvector_64 reg) v s) tr) :
  let old := ST.register_lookup (ST.R_bitvector_64 reg) s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR addr src (ST.Regidx rd) ST.CSRRS
        (Sail.csr_access_type ST.CSRRS
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd old
       else sail_xwrite
         (ST.register_set (ST.R_bitvector_64 reg) (bv_or old src) s) rd old) tr.
Proof.
  intros old.
  destruct z.
  - assert (Hacc : Sail.csr_access_type ST.CSRRS
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true = ST.CSRRead)
      by reflexivity.
    rewrite Hacc. cbn.
    destruct (doCSR_supervisor_read_core addr reg fallback s rd ST.CSRRS src
      old Hpriv eq_refl H344 H144 Hcheck Hread) as [tr H].
    exact (ex_intro _ tr H).
  - assert (Hacc : Sail.csr_access_type ST.CSRRS
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) false =
        ST.CSRReadWrite) by reflexivity.
    rewrite Hacc. cbn.
    destruct (doCSR_supervisor_readwrite_core addr reg fallback s rd ST.CSRRS
      src old Hpriv eq_refl H344 H144 Hcheck Hread Hwrite) as [tr H].
    exists tr. cbn [csr_write_val]. exact H.
Qed.

Theorem doCSR_csrrc_supervisor_machine addr (reg : ST.register_bitvector_64) fallback s rd
    (src : word64) (z : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (H344 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "344" 0)) = false)
    (H144 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "144" 0)) = false)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hread : exists tr, sail_run (with_registers fallback)
      (Sail.read_CSR addr) s (ST.register_lookup (ST.R_bitvector_64 reg) s) s tr)
    (Hwrite : forall v : word64,
      exists tr, sail_run (with_registers fallback)
        (Sail.write_CSR addr v) s (@Values.Ok word64 unit v)
        (ST.register_set (ST.R_bitvector_64 reg) v s) tr) :
  let old := ST.register_lookup (ST.R_bitvector_64 reg) s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR addr src (ST.Regidx rd) ST.CSRRC
        (Sail.csr_access_type ST.CSRRC
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd old
       else sail_xwrite
         (ST.register_set (ST.R_bitvector_64 reg) (bv_and old (bv_not src)) s) rd old) tr.
Proof.
  intros old.
  destruct z.
  - assert (Hacc : Sail.csr_access_type ST.CSRRC
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true = ST.CSRRead)
      by reflexivity.
    rewrite Hacc. cbn.
    destruct (doCSR_supervisor_read_core addr reg fallback s rd ST.CSRRC src
      old Hpriv eq_refl H344 H144 Hcheck Hread) as [tr H].
    exact (ex_intro _ tr H).
  - assert (Hacc : Sail.csr_access_type ST.CSRRC
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) false =
        ST.CSRReadWrite) by reflexivity.
    rewrite Hacc. cbn.
    destruct (doCSR_supervisor_readwrite_core addr reg fallback s rd ST.CSRRC
      src old Hpriv eq_refl H344 H144 Hcheck Hread Hwrite) as [tr H].
    exists tr. cbn [csr_write_val]. exact H.
Qed.

(** ** Instantiations: [sscratch] (0x140) *)

Corollary doCSR_csrrw_sscratch_machine fallback s rd (src : word64) (b : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  let old := ST.register_lookup plain_sscratch_reg s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_sscratch_addr src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
       then sail_xwrite (ST.register_set plain_sscratch_reg src s) rd
         (Sail.zeros' 64)
       else sail_xwrite (ST.register_set plain_sscratch_reg src s) rd old) tr.
Proof.
  intros old.
  apply (doCSR_csrrw_supervisor_machine plain_sscratch_addr
    ST.sscratch fallback s rd src b Hpriv
    eq_vec_sscratch_344 eq_vec_sscratch_144
    (fun access => check_CSR_result_sscratch_machine_all_runs fallback s
      access HS)
    (sail_read_sscratch_exact fallback s Hpriv)
    (fun v => sail_write_sscratch_exact fallback s v Hpriv)).
Qed.

Corollary doCSR_csrrs_sscratch_machine fallback s rd (src : word64) (z : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  let old := ST.register_lookup plain_sscratch_reg s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_sscratch_addr src (ST.Regidx rd) ST.CSRRS
        (Sail.csr_access_type ST.CSRRS
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd old
       else sail_xwrite
         (ST.register_set plain_sscratch_reg (bv_or old src) s) rd old) tr.
Proof.
  intros old.
  apply (doCSR_csrrs_supervisor_machine plain_sscratch_addr
    ST.sscratch fallback s rd src z Hpriv
    eq_vec_sscratch_344 eq_vec_sscratch_144
    (fun access => check_CSR_result_sscratch_machine_all_runs fallback s
      access HS)
    (sail_read_sscratch_exact fallback s Hpriv)
    (fun v => sail_write_sscratch_exact fallback s v Hpriv)).
Qed.

Corollary doCSR_csrrc_sscratch_machine fallback s rd (src : word64) (z : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  let old := ST.register_lookup plain_sscratch_reg s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_sscratch_addr src (ST.Regidx rd) ST.CSRRC
        (Sail.csr_access_type ST.CSRRC
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd old
       else sail_xwrite
         (ST.register_set plain_sscratch_reg (bv_and old (bv_not src)) s) rd
         old) tr.
Proof.
  intros old.
  apply (doCSR_csrrc_supervisor_machine plain_sscratch_addr
    ST.sscratch fallback s rd src z Hpriv
    eq_vec_sscratch_344 eq_vec_sscratch_144
    (fun access => check_CSR_result_sscratch_machine_all_runs fallback s
      access HS)
    (sail_read_sscratch_exact fallback s Hpriv)
    (fun v => sail_write_sscratch_exact fallback s v Hpriv)).
Qed.

(** ** Instantiations: [stval] (0x143) *)

Corollary doCSR_csrrw_stval_machine fallback s rd (src : word64) (b : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  let old := ST.register_lookup plain_stval_reg s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_stval_addr src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
       then sail_xwrite (ST.register_set plain_stval_reg src s) rd
         (Sail.zeros' 64)
       else sail_xwrite (ST.register_set plain_stval_reg src s) rd old) tr.
Proof.
  intros old.
  apply (doCSR_csrrw_supervisor_machine plain_stval_addr ST.stval
    fallback s rd src b Hpriv eq_vec_stval_344 eq_vec_stval_144
    (fun access => check_CSR_result_stval_machine_all_runs fallback s
      access HS)
    (sail_read_stval_exact fallback s Hpriv)
    (fun v => sail_write_stval_exact fallback s v Hpriv)).
Qed.

Corollary doCSR_csrrs_stval_machine fallback s rd (src : word64) (z : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  let old := ST.register_lookup plain_stval_reg s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_stval_addr src (ST.Regidx rd) ST.CSRRS
        (Sail.csr_access_type ST.CSRRS
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd old
       else sail_xwrite
         (ST.register_set plain_stval_reg (bv_or old src) s) rd old) tr.
Proof.
  intros old.
  apply (doCSR_csrrs_supervisor_machine plain_stval_addr ST.stval
    fallback s rd src z Hpriv eq_vec_stval_344 eq_vec_stval_144
    (fun access => check_CSR_result_stval_machine_all_runs fallback s
      access HS)
    (sail_read_stval_exact fallback s Hpriv)
    (fun v => sail_write_stval_exact fallback s v Hpriv)).
Qed.

Corollary doCSR_csrrc_stval_machine fallback s rd (src : word64) (z : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  let old := ST.register_lookup plain_stval_reg s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_stval_addr src (ST.Regidx rd) ST.CSRRC
        (Sail.csr_access_type ST.CSRRC
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd old
       else sail_xwrite
         (ST.register_set plain_stval_reg (bv_and old (bv_not src)) s) rd
         old) tr.
Proof.
  intros old.
  apply (doCSR_csrrc_supervisor_machine plain_stval_addr ST.stval
    fallback s rd src z Hpriv eq_vec_stval_344 eq_vec_stval_144
    (fun access => check_CSR_result_stval_machine_all_runs fallback s
      access HS)
    (sail_read_stval_exact fallback s Hpriv)
    (fun v => sail_write_stval_exact fallback s v Hpriv)).
Qed.
