(** * Paired hart instruction bodies for machine mcountinhibit CSRRW/I *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  XRegBridge PCBridge ClockBridge FenceEquiv MachineRegisterEquiv CsrExecCore
  CsrEquiv_PlainRw CsrEquiv_DecodeMscratch ScalarAccessLoadState
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  ScalarAccessMscratchWriteback ScalarAccessMachineStatusWriteHart
  CounterCsrWrite ScalarAccessMachineMcountinhibitRead CsrEquiv_TrapCsrs
  CsrEquiv_SupervisorVecSatp.
From RocqVMProofs.SailEquiv Require SailPostlude CsrBodyMcountinhibit.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.


Definition scalar_mcountinhibit_csrrw_source_insn operand rd (immediate : bool) : Instr :=
  if immediate then I_CSRImm CsrRW rd operand scalar_mcountinhibit_addr
  else I_CSRReg CsrRW rd operand scalar_mcountinhibit_addr.

Definition scalar_mcountinhibit_csrrw_old h (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
  else zext64 (csr_mcountinhibit (hart_csr h)).

Local Lemma scalar_mcountinhibit_set_hart_frame h s v cs' :
  R_hart h s ->
  csr_write (hart_csr h) PrivM scalar_mcountinhibit_addr v = Some cs' ->
  R_hart (set_csr h cs') (write_mcountinhibit_state s v).
Proof.
  intros Hrel Hwrite.
  destruct Hrel as [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  assert (Hx' : R_xregs (set_csr h cs') (write_mcountinhibit_state s v)).
  { intro r. specialize (Hx r).
    unfold sail_xread in *.
    destruct (sail_xreg r) as [x|] eqn:Hr; [|exact Hx].
    unfold write_mcountinhibit_state. rewrite register_lookup_set_other by reflexivity.
    exact Hx. }
  inversion Hwrite; subst cs'; unfold write_mcountinhibit_state; constructor.
  all: try solve [exact Hx'].
  all: try solve [unfold R_pc, sail_pc in *; rewrite register_lookup_set_other by reflexivity; exact Hpc].
  all: try solve [unfold R_privilege in *; rewrite register_lookup_set_other by reflexivity; exact Hpriv].
  all: try solve [destruct Hmc; constructor;
    rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [destruct Hsc; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [destruct Hextra; constructor;
    first [rewrite register_lookup_set_same; reflexivity | rewrite register_lookup_set_other by reflexivity; assumption]].
  all: try solve [destruct Hcnt; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [unfold R_counter_inhibit in *; rewrite register_lookup_set_same; reflexivity].
  all: try solve [intro r; unfold sail_fread; rewrite register_lookup_set_other by reflexivity; apply Hfr].
  all: try solve [unfold R_fcsr in *; rewrite register_lookup_set_other by reflexivity; exact Hfcsr].
  all: try solve [destruct Hpmp as [Hcfg Haddr]; constructor; intro i;
    [unfold sail_pmpcfg_at | unfold sail_pmpaddr_at]; rewrite register_lookup_set_other by reflexivity;
    [exact (Hcfg i) | exact (Haddr i)]].
  all: try solve [unfold R_wait, sail_hart_state in *; rewrite register_lookup_set_other by reflexivity; exact Hwait].
  all: try solve [destruct Hb; constructor; try rewrite register_lookup_set_other by reflexivity; assumption].
Qed.

Theorem scalar_mcountinhibit_csrrw_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic operand rd (immediate : bool) cs' :
  let addr := scalar_mcountinhibit_addr in
  let h_read := set_icache (set_tlb h tlb) ic in
  let src := scalar_status_operand h immediate operand in
  let source_insn := scalar_mcountinhibit_csrrw_source_insn operand rd immediate in
  let old := scalar_mcountinhibit_csrrw_old h rd in
  let h_write := write_xreg (set_csr h_read cs') rd old in
  let next := bv_add_Z (hart_pc h) 4 in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  csr_write (hart_csr h) PrivM addr src = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_csr_to (hart_csr h) addr true h_write next).
Proof.
  intros addr h_read src source_insn old h_write next Hpriv Hwait Hnone Hwrite Hfetch.
  assert (Hlatch : csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs' = cs').
  { reflexivity. }
  unfold h_write. rewrite <- Hlatch.
  eapply StepUsing_CSR with (op := CsrRW) (ins := source_insn)
    (rd := rd) (src_v := src) (do_write := true) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - destruct immediate; [right | left]; exists operand; repeat split.
  - unfold old, scalar_mcountinhibit_csrrw_old.
    destruct (bool_decide (bv_unsigned rd = 0)); [reflexivity|].
    rewrite Hpriv. reflexivity.
  - now rewrite Hpriv.
Qed.



Theorem scalar_doCSR_mcountinhibit_csrrw_runs fallback s rd src (zero : bool) :
  let old := if Instances.generic_eq (ST.Regidx rd) Sail.zreg
    then Sail.zeros' 64 else scalar_mcountinhibit_lookup s in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR scalar_mcountinhibit_addr src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite (write_mcountinhibit_state s src) rd old) tr.
Proof.
  intros old Hpriv.
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as (tp & Hp).
  destruct (sail_read_mcountinhibit_exact fallback s) as (tr & Hr).
  destruct (sail_write_mcountinhibit_exact fallback s src) as (tw & Hw).
  destruct (sail_wX_bits_runs fallback (write_mcountinhibit_state s src) rd old) as (tx & Hx).
  assert (Hcheck : forall access,
    Sail.check_CSR_result scalar_mcountinhibit_addr ST.Machine access =
      ST.returnM (ST.CSR_Check_OK tt)) by (destruct access; vm_compute; reflexivity).
  pose proof CsrBodyMcountinhibit.eq_vec_mcountinhibit_344 as H344.
  pose proof CsrBodyMcountinhibit.eq_vec_mcountinhibit_144 as H144.
  fold scalar_mcountinhibit_addr in H344, H144, Hw.
  unfold old in Hx. unfold Sail.doCSR.
  destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg).
  - exists (tp ++ tp ++ tw ++ tx ++ [])%list.
    eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv.
    cbn [Sail.csr_access_type]. rewrite Hcheck, bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, H344, H144.
    rewrite CsrBodyMcountinhibit.generic_neq_csrwrite_self, CsrBodyMcountinhibit.generic_eq_csrwrite_csrread.
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta. eapply sail_run_bind; [exact Hx | constructor].
  - exists (tp ++ tp ++ tr ++ tw ++ tx ++ [])%list.
    eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv.
    cbn [Sail.csr_access_type]. rewrite Hcheck, bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta. rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta. eapply sail_run_bind; [exact Hx | constructor].
Qed.


Theorem scalar_sail_mcountinhibit_csrrw_hart_body board mem h s
    (operand rd : reg_id) (immediate : bool) cs' :
  let addr := scalar_mcountinhibit_addr in
  let value := scalar_status_operand h immediate operand in
  let old := scalar_mcountinhibit_csrrw_old h rd in
  let insn := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate ST.CSRRW in
  let body := sail_xwrite (write_mcountinhibit_state s value) rd old in
  R_hart h s -> hart_priv h = PrivM ->
  csr_write (hart_csr h) PrivM addr value = Some cs' ->
  (exists tr, sail_run (sail_scalar_physical_effects board) (Sail.execute insn)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) tr) /\
  R_hart (write_xreg (set_csr h cs') rd old) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros addr value old insn body Hrel Hmachine Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  assert (Hold : scalar_mcountinhibit_lookup s = zext64 (csr_mcountinhibit (hart_csr h))).
  { pose proof (R_hart_counter_inhibit _ _ Hrel) as Hinh.
    unfold scalar_mcountinhibit_lookup, R_counter_inhibit in *.
    now rewrite <- Hinh. }
  set (raw_src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  assert (Hsrc : raw_src = value).
  { destruct immediate; [reflexivity | symmetry; exact (R_hart_xregs _ _ Hrel operand)]. }
  assert (Hrd : Instances.generic_eq (ST.Regidx rd) Sail.zreg = bool_decide (bv_unsigned rd = 0))
    by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero rd).
  assert (Hzero : Sail.zeros' 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
  assert (Hrun : exists tr, sail_run (with_registers reject_effects) (Sail.execute insn)
    s Sail.RETIRE_SUCCESS body tr).
  { set (zero := bool_decide (bv_unsigned operand = 0)).
    destruct (scalar_doCSR_mcountinhibit_csrrw_runs reject_effects s rd raw_src zero Hpriv)
      as (tdo & Hdo).
    change (sail_run (with_registers reject_effects)
      (Sail.doCSR addr raw_src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
      s Sail.RETIRE_SUCCESS (sail_xwrite (write_mcountinhibit_state s raw_src) rd
        (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
          else scalar_mcountinhibit_lookup s)) tdo) in Hdo.
    assert (Hbody : sail_xwrite (write_mcountinhibit_state s raw_src) rd
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
        else scalar_mcountinhibit_lookup s) = body).
    { unfold body, old, scalar_mcountinhibit_csrrw_old. now rewrite Hsrc, Hrd, Hzero, Hold. }
    rewrite Hbody in Hdo.
    change (sail_run (with_registers reject_effects)
      (Sail.doCSR addr raw_src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
      s Sail.RETIRE_SUCCESS body tdo) in Hdo.
    destruct immediate.
    - assert (Htest : @eq_vec 5 operand (Sail.zeros' 5) = zero).
      { unfold zero. apply Bool.eq_true_iff_eq. rewrite eq_vec_true_iff, bool_decide_eq_true.
        split; [intros ->; reflexivity | intro Hopzero; apply bv_eq; exact Hopzero]. }
      apply (execute_csr_imm_from_doCSR reject_effects s addr operand rd ST.CSRRW body tdo).
      rewrite Htest. exact Hdo.
    - assert (Htest : Instances.generic_eq (ST.Regidx operand) Sail.zreg = zero)
        by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero operand).
      apply (execute_csr_reg_from_doCSR reject_effects s addr operand rd ST.CSRRW body tdo).
      change (sail_run (with_registers reject_effects)
        (Sail.doCSR addr (sail_xread s operand) (ST.Regidx rd) ST.CSRRW
          (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg)
            (Instances.generic_eq (ST.Regidx operand) Sail.zreg)))
        s Sail.RETIRE_SUCCESS body tdo).
      rewrite Htest. exact Hdo. }
  destruct Hrun as [tr Hrun].
  split.
  - exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - unfold body. split.
    + apply R_hart_write_xreg. exact (scalar_mcountinhibit_set_hart_frame h s value cs' Hrel Hwrite).
    + rewrite xwrite_preserves_sail_nextpc. apply CsrBodyMcountinhibit.write_mcountinhibit_state_preserves_nextpc.
Qed.
