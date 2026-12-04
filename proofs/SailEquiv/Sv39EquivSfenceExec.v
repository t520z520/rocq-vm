From Stdlib Require Import List ZArith Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord Instances.
From Riscv Require Import sail_riscv_types.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge
  MachineRegisterEquiv HartStateEquiv FenceEquiv Sv39Equiv.

Import ListNotations.
Open Scope Z_scope.

(** The selection of all entries depends on the register number.
    A nonzero register containing zero supplies an explicit selector. *)
Definition sfence_va_selector (h : HartState) (rs : reg_id) : option word64 :=
  if bool_decide (bv_unsigned rs = 0) then None else Some (read_xreg h rs).

Definition sfence_asid_selector (h : HartState) (rs : reg_id) : option asid_t :=
  if bool_decide (bv_unsigned rs = 0) then None else Some (bv_extract 0 16 (read_xreg h rs)).

Local Lemma sfence_regidx_nonzero (rs : reg_id) :
  Instances.generic_neq (ST.Regidx rs) Sail.zreg = negb (bool_decide (bv_unsigned rs = 0)).
Proof.
  unfold Instances.generic_neq, Instances.generic_eq.
  f_equal. apply bool_decide_ext.
  change (ST.Regidx rs = ST.Regidx (Z_to_bv 5 0) <-> bv_unsigned rs = 0).
  split.
  - intro Heq. injection Heq as ->. reflexivity.
  - intro Hz. f_equal. apply bv_eq. exact Hz.
Qed.

Local Lemma sfence_read_reg_run s r :
  exists tr, sail_run sfence_handler (ST.Defs.read_reg r) s (ST.register_lookup r s) s tr.
Proof.
  eexists. eapply SailRunNext; [reflexivity | constructor].
Qed.

Local Lemma sfence_rx_run h s rs :
  R_xregs h s ->
  exists tr, sail_run sfence_handler (Sail.rX_bits (ST.Regidx rs)) s (read_xreg h rs) s tr.
Proof.
  intro Hx. rewrite (Hx rs), sail_rX_bits_shape. unfold sail_xread.
  destruct (sail_xreg rs); eexists.
  - eapply SailRunNext; [reflexivity | constructor].
  - replace (Z_to_bv 64 0) with Sail.zero_reg by (apply bv_eq; reflexivity). constructor.
Qed.

Local Lemma sfence_selector_run {A} h s rs (f g : word64 -> A) :
  R_xregs h s ->
  (forall v, f v = g v) ->
  exists tr, sail_run sfence_handler
    (if Instances.generic_neq (ST.Regidx rs) Sail.zreg
     then ST.Defs.bind (Sail.rX_bits (ST.Regidx rs)) (fun v => ST.returnM (Some (f v)))
     else ST.returnM None)
    s (if bool_decide (bv_unsigned rs = 0) then None else Some (g (read_xreg h rs))) s tr.
Proof.
  intros Hx Hfg. rewrite sfence_regidx_nonzero.
  destruct (bool_decide (bv_unsigned rs = 0)) eqn:Hrs.
  all: lazymatch goal with
  | |- exists tr, sail_run _ (if negb ?test then _ else _) _ _ _ _ =>
      let Htest := fresh in
      first [assert (Htest : test = true) by exact Hrs
            |assert (Htest : test = false) by exact Hrs];
      rewrite Htest; clear Htest
  end.
  - eexists. constructor.
  - destruct (sfence_rx_run h s rs Hx) as [tr Hread].
    exists (tr ++ [])%list. eapply sail_run_bind; [exact Hread |].
    cbn beta. rewrite Hfg. constructor.
Qed.

Local Lemma sfence_asid_extract (v : word64) :
  @Sail.zero_extend' 16 16 (@subrange_vec_dec 64 v (Sail.asidlen - 1) 0) = bv_extract 0 16 v.
Proof.
  change (Sail.asidlen - 1) with 15.
  unfold subrange_vec_dec. rewrite autocast_refl. unfold to_word_idx.
  rewrite MachineWord.cast_idx_refl.
  change (bv_zero_extend 16 (bv_extract 0 16 v) = bv_extract 0 16 v).
  apply bv_zero_extend_idemp.
Qed.

Local Definition sfence_asid_program (rs : reg_id) : ST.M (option asid_t) :=
  if Instances.generic_neq (ST.Regidx rs) Sail.zreg
  then ST.Defs.bind (Sail.rX_bits (ST.Regidx rs)) (fun v =>
    ST.returnM (Some (@Sail.zero_extend' 16 16 (@subrange_vec_dec 64 v (Sail.asidlen - 1) 0))))
  else ST.returnM None.

Local Lemma sfence_asid_run h s rs :
  R_xregs h s ->
  exists tr, sail_run sfence_handler (sfence_asid_program rs) s (sfence_asid_selector h rs) s tr.
Proof.
  intro Hx. unfold sfence_asid_program, sfence_asid_selector.
  eapply sfence_selector_run; [exact Hx | exact sfence_asid_extract].
Qed.

Local Lemma sfence_tvm_agrees cs s :
  R_machine_csrs cs s ->
  @eq_vec 1 (Sail._get_Mstatus_TVM (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s))
    ('b"1") = bv_bit (csr_mstatus cs) mstatus_TVM_bit.
Proof.
  intro Hcs. rewrite (R_mc_mstatus _ _ Hcs).
  unfold Sail._get_Mstatus_TVM, subrange_vec_dec.
  rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  exact (Sv39Equiv.sail_one_test_bit 64 mstatus_TVM_bit (csr_mstatus cs)).
Qed.

Local Lemma sfence_bind_return {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.

(** The S-stage suffix after selection of operands and architectural
    privilege. This is the branch taken by both permitted and denied runs. *)
Local Definition sfence_s_stage_body (h : HartState) (rs1 rs2 : reg_id) : ST.M ST.ExecutionResult :=
  let flush := ST.Defs.bind0
    (Sail.flush_TLB (sfence_asid_selector h rs2) None (sfence_va_selector h rs1) ST.S_Stage)
    (ST.returnM Sail.RETIRE_SUCCESS) in
  match hart_priv h with
  | PrivM => flush
  | PrivS => if bv_bit (csr_mstatus (hart_csr h)) mstatus_TVM_bit
      then ST.returnM (ST.Illegal_Instruction tt) else flush
  | PrivU => ST.returnM (ST.Illegal_Instruction tt)
  end.

Local Lemma sail_execute_sfence_s_stage h s s' rs1 rs2 result t_body :
  R_hart h s ->
  sail_run sfence_handler (sfence_s_stage_body h rs1 rs2) s result s' t_body ->
  exists tr, sail_run sfence_handler
    (Sail.execute (ST.SFENCE_VMA (ST.Regidx rs1, ST.Regidx rs2)))
    s result s' tr.
Proof.
  intros Hh Hbody.
  pose proof (R_hart_xregs _ _ Hh) as Hx.
  destruct (sfence_selector_run h s rs1 (fun v : word64 => v) (fun v => v) Hx
    (fun _ => eq_refl)) as [t_va Hva].
  destruct (sfence_asid_run h s rs2 Hx) as [t_asid Hasid].
  destruct (sfence_read_reg_run s (ST.R_Privilege ST.cur_privilege)) as [t_priv Hpriv].
  pose proof (R_hart_privilege _ _ Hh) as Hcur.
  change (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s =
    sail_privilege_of (hart_priv h)) in Hcur.
  assert (Hnonvirtual : Instances.generic_eq
    (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s) ST.VirtualSupervisor = false).
  { rewrite Hcur. destruct (hart_priv h); reflexivity. }
  destruct (sfence_read_reg_run s (ST.R_bitvector_64 ST.mstatus)) as [t_status Hstatus].
  set (t_suffix := match hart_priv h with
                   | PrivS => (t_status ++ t_body)%list
                   | _ => t_body
                   end).
  exists (t_va ++ t_asid ++ t_priv ++ t_priv ++ t_suffix)%list.
  change (Sail.execute (ST.SFENCE_VMA (ST.Regidx rs1, ST.Regidx rs2))) with
    (Sail.execute_SFENCE_VMA (ST.Regidx rs1) (ST.Regidx rs2)).
  unfold Sail.execute_SFENCE_VMA.
  eapply sail_run_bind with (v := sfence_va_selector h rs1) (tr1 := t_va); [exact Hva |].
  cbn beta.
  eapply sail_run_bind with (m := sfence_asid_program rs2)
    (v := sfence_asid_selector h rs2) (tr1 := t_asid);
    [exact Hasid |].
  cbn beta.
  eapply sail_run_bind with (tr1 := t_priv); [exact Hpriv |].
  cbn beta.
  lazymatch goal with
  | |- sail_run _ (ST.Defs.bind (if ?test then _ else _) _) _ _ _ _ =>
    replace test with false by (symmetry; exact Hnonvirtual)
  end.
  cbn iota.
  rewrite sfence_bind_return.
  cbn beta.
  eapply sail_run_bind with (tr1 := t_priv); [exact Hpriv |].
  cbn beta.
  lazymatch goal with
  | |- context [ST.register_lookup ?r s] =>
    replace (ST.register_lookup r s) with (sail_privilege_of (hart_priv h))
      by (symmetry; exact Hcur)
  end.
  unfold sfence_s_stage_body in Hbody.
  unfold t_suffix.
  destruct (hart_priv h); cbn [sail_privilege_of]; try solve [exact Hbody].
  eapply sail_run_bind with (tr1 := t_status); [exact Hstatus |].
  cbn beta zeta.
  lazymatch goal with
  | |- sail_run _ (if ?test then _ else _) _ _ _ _ =>
    replace test with (bv_bit (csr_mstatus (hart_csr h)) mstatus_TVM_bit)
      by (symmetry; exact (sfence_tvm_agrees _ _ (R_hart_machine_csrs _ _ Hh)))
  end.
  exact Hbody.
Qed.

(** The generated machine/supervisor instruction reads the two selectors
    and executes the supplied S-stage flush. *)
Theorem sail_execute_sfence_vma_from_flush h s s' rs1 rs2 t_flush :
  R_hart h s ->
  (hart_priv h = PrivM \/
    (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TVM_bit = false)) ->
  sail_run sfence_handler
    (Sail.flush_TLB (sfence_asid_selector h rs2) None (sfence_va_selector h rs1) ST.S_Stage)
    s tt s' t_flush ->
  exists tr, sail_run sfence_handler
    (Sail.execute (ST.SFENCE_VMA (ST.Regidx rs1, ST.Regidx rs2)))
    s Sail.RETIRE_SUCCESS s' tr.
Proof.
  intros Hh Hallowed Hflush.
  eapply (sail_execute_sfence_s_stage h s s' rs1 rs2 Sail.RETIRE_SUCCESS (t_flush ++ [])%list Hh).
  unfold sfence_s_stage_body.
  destruct Hallowed as [-> | [-> Htvm]].
  - eapply sail_run_bind; [exact Hflush | constructor].
  - rewrite Htvm. eapply sail_run_bind; [exact Hflush | constructor].
Qed.

(** In the ordinary U/S profile the two denied privilege paths leave the
    TLB untouched. The Sail body returns its illegal-instruction result. *)
Theorem sail_execute_sfence_vma_privilege_denied h s rs1 rs2 :
  R_hart h s ->
  (hart_priv h = PrivU \/
    (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TVM_bit = true)) ->
  exists tr, sail_run sfence_handler
    (Sail.execute (ST.SFENCE_VMA (ST.Regidx rs1, ST.Regidx rs2)))
    s (ST.Illegal_Instruction tt) s tr.
Proof.
  intros Hh Hdenied.
  eapply (sail_execute_sfence_s_stage h s s rs1 rs2 (ST.Illegal_Instruction tt) [] Hh).
  unfold sfence_s_stage_body.
  destruct Hdenied as [-> | [-> Htvm]].
  - constructor.
  - rewrite Htvm. constructor.
Qed.
