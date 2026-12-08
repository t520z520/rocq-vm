(** * Paired hart instruction bodies for machine pmpcfg0 and pmpcfg2 CSRRS/CSRRC and immediate forms *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR PMP Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  XRegBridge PCBridge ClockBridge FenceEquiv MachineRegisterEquiv CsrExecCore
  CsrEquiv_PlainRw CsrEquiv_TrapCsrs CsrEquiv_SupervisorVecSatp CounterCsrWrite CsrComposition CsrEquiv_DecodeMscratch ScalarAccessLoadState
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  MisaPreservation ScalarAccessMscratchWriteback ScalarAccessPmpcfgCsrWrite ScalarAccessPmpcfgRegisterWrite ScalarAccessPmpcfgCsrRelation
  ScalarAccessPmpcfgWriteBody
  ScalarAccessMachineStatusWriteHart ScalarAccessCauseModify ScalarAccessCauseModifySource
  ScalarAccessPmpcfgPackRelation ScalarAccessCsrDecodeComplete ScalarAccessCsrDecodeSymbolicComplete.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_pmpcfg_modify_source_insn second operand rd immediate clear : Instr :=
  let addr := scalar_pmpcfg_csr_addr second in
  let op := vm_csrop (scalar_cause_modify_op clear) in
  if immediate : bool then I_CSRImm op rd operand addr else I_CSRReg op rd operand addr.

Definition scalar_pmpcfg_modify_word second operand rd immediate clear :=
  encode_csr_raw (scalar_pmpcfg_csr_addr second) operand rd immediate
    (scalar_cause_modify_op clear).

Definition scalar_pmpcfg_modify_sail_insn second operand rd immediate clear :=
  sail_csr_decoded (scalar_pmpcfg_csr_addr second) operand rd immediate
    (scalar_cause_modify_op clear).

Theorem scalar_pmpcfg_modify_decode_iff word second operand rd immediate clear :
  decode32 word = Some (scalar_pmpcfg_modify_source_insn second operand rd immediate clear) <->
  word = scalar_pmpcfg_modify_word second operand rd immediate clear.
Proof.
  destruct immediate.
  - change (decode32 word = Some
      (I_CSRImm (vm_csrop (scalar_cause_modify_op clear)) rd operand (scalar_pmpcfg_csr_addr second)) <->
      word = encode_csr_imm (scalar_pmpcfg_csr_addr second) operand rd (scalar_cause_modify_op clear)).
    split; [apply scalar_decoded_csrimm_is_encoded | intros ->; apply vm_decode_csr_imm].
  - change (decode32 word = Some
      (I_CSRReg (vm_csrop (scalar_cause_modify_op clear)) rd operand (scalar_pmpcfg_csr_addr second)) <->
      word = encode_csr_reg (scalar_pmpcfg_csr_addr second) operand rd (scalar_cause_modify_op clear)).
    split; [apply scalar_decoded_csrreg_is_encoded | intros ->; apply vm_decode_csr_reg].
Qed.

Theorem sail_decode_pmpcfg_modify_exact second operand rd immediate clear :
  Sail.ext_decode (scalar_pmpcfg_modify_word second operand rd immediate clear) =
    ST.returnM (scalar_pmpcfg_modify_sail_insn second operand rd immediate clear).
Proof. apply scalar_sail_decode_csr_symbolic. Qed.

Definition scalar_pmpcfg_modify_csr h second operand immediate clear : option CsrState :=
  if bool_decide (bv_unsigned operand = 0) then Some (hart_csr h)
  else csr_write (hart_csr h) PrivM (scalar_pmpcfg_csr_addr second)
    (scalar_cause_modify_value
      (pack_pmpcfg_8 (csr_pmp (hart_csr h)) (scalar_pmpcfg_source_base second))
      (scalar_status_operand h immediate operand) clear).

Lemma scalar_pmpcfg_modify_csr_available h second operand immediate clear :
  exists cs', scalar_pmpcfg_modify_csr h second operand immediate clear = Some cs'.
Proof.
  unfold scalar_pmpcfg_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - exists (hart_csr h). reflexivity.
  - destruct second; eexists; reflexivity.
Qed.

Lemma scalar_pmpcfg_modify_csr_frame h second operand immediate clear cs' :
  scalar_pmpcfg_modify_csr h second operand immediate clear = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit (hart_csr h) /\
  csr_mip_sw cs' = csr_mip_sw (hart_csr h) /\ sstc_enabled cs' = sstc_enabled (hart_csr h).
Proof.
  unfold scalar_pmpcfg_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. repeat split.
  - destruct second; intro Hwrite; inversion Hwrite; repeat split.
Qed.

Theorem scalar_pmpcfg_modify_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic second operand rd immediate clear cs' :
  let addr := scalar_pmpcfg_csr_addr second in
  let old := pack_pmpcfg_8 (csr_pmp (hart_csr h)) (scalar_pmpcfg_source_base second) in
  let writeback := scalar_pmpcfg_csrrw_old second h rd in
  let h_read := set_icache (set_tlb h tlb) ic in
  let next := bv_add_Z (hart_pc h) 4 in
  let do_write := negb (bool_decide (bv_unsigned operand = 0)) in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_pmpcfg_modify_csr h second operand immediate clear = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw
    (Some (scalar_pmpcfg_modify_source_insn second operand rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_csr_to (hart_csr h) addr do_write
      (write_xreg (set_csr h_read cs') rd writeback) next).
Proof.
  intros addr old writeback h_read next do_write Hpriv Hwait Hnone Hwrite Hfetch.
  assert (Hmask : write_xreg (set_csr h_read cs') rd writeback = write_xreg (set_csr h_read cs') rd old).
  { unfold writeback, scalar_pmpcfg_csrrw_old, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  rewrite Hmask.
  set (h_write := write_xreg (set_csr h_read cs') rd old).
  assert (Hlatch : (if do_write then csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs'
    else cs') = cs').
  { unfold addr. destruct do_write, second; reflexivity. }
  unfold h_write.
  replace cs' with (if do_write then csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs'
    else cs') at 1 by exact Hlatch.
  eapply StepUsing_CSR with (op := scalar_cause_modify_source_op clear)
    (ins := scalar_pmpcfg_modify_source_insn second operand rd immediate clear)
    (rd := rd) (src_v := scalar_status_operand h immediate operand) (do_write := do_write)
    (old_v := old) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold scalar_pmpcfg_modify_source_insn, scalar_status_operand, scalar_cause_modify_source_op.
    destruct immediate, clear; [right | right | left | left]; exists operand; repeat split.
  - unfold scalar_cause_modify_source_op, old.
    destruct clear; rewrite Hpriv; destruct second; reflexivity.
  - unfold do_write, scalar_cause_modify_source_op.
    unfold scalar_pmpcfg_modify_csr, scalar_cause_modify_value in Hwrite.
    destruct (bool_decide (bv_unsigned operand = 0)); destruct clear;
      cbn [negb] in *; try (inversion Hwrite; reflexivity); now rewrite Hpriv.
Qed.


Theorem scalar_doCSR_pmpcfg_modify_runs fallback s second rd src clear (zero : bool) :
  let addr := scalar_pmpcfg_csr_addr second in
  let old := scalar_sail_pmpcfg_packed second s in
  let op := scalar_cause_modify_op clear in
  let value := scalar_cause_modify_value old src clear in
  let changed := if zero then s else scalar_pmpcfg_register_write_state second s value in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR addr src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite changed rd old) tr.
Proof.
  intros addr old op value changed Hpriv.
  destruct zero.
  - assert (Hacc : Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true =
      ST.CSRRead) by (destruct clear; reflexivity).
    assert (Hcheck : Sail.check_CSR_result addr ST.Machine ST.CSRRead =
      ST.returnM (ST.CSR_Check_OK tt)) by (destruct second; vm_compute; reflexivity).
    assert (H344 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false)
      by (destruct second; reflexivity).
    assert (H144 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false)
      by (destruct second; reflexivity).
    destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as (tp & Hp).
    destruct (sail_pmpcfg_csr_read_exact fallback second s) as (tr & Hr).
    destruct (sail_wX_bits_runs fallback s rd old) as (tx & Hx).
    rewrite Hacc.
    exists (tp ++ tp ++ tr ++ tx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, Hcheck, bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta. rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hx | constructor].
  - assert (Hacc : Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) false =
      ST.CSRReadWrite) by (destruct clear; reflexivity).
    assert (Hcheck : Sail.check_CSR_result addr ST.Machine ST.CSRReadWrite =
      ST.returnM (ST.CSR_Check_OK tt)) by (destruct second; vm_compute; reflexivity).
    assert (H344 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false)
      by (destruct second; reflexivity).
    assert (H144 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false)
      by (destruct second; reflexivity).
    destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as (tp & Hp).
    destruct (sail_pmpcfg_csr_read_exact fallback second s) as (tr & Hr).
    destruct (sail_pmpcfg_csr_write_exact fallback second s value) as (tw & Hw).
    destruct (sail_wX_bits_runs fallback changed rd old) as (tx & Hx).
    rewrite Hacc.
    exists (tp ++ tp ++ tr ++ tw ++ tx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, Hcheck, bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta. rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. destruct clear.
    all: eapply sail_run_bind; [exact Hw |].
    all: cbn beta iota zeta; eapply sail_run_bind; [exact Hx | constructor].
Qed.


Theorem scalar_sail_pmpcfg_modify_hart_body board mem h s second (operand rd : reg_id) immediate clear cs' :
  let addr := scalar_pmpcfg_csr_addr second in
  let op := scalar_cause_modify_op clear in
  let writeback := scalar_pmpcfg_csrrw_old second h rd in
  let zero := bool_decide (bv_unsigned operand = 0) in
  let value := scalar_cause_modify_value
    (pack_pmpcfg_8 (csr_pmp (hart_csr h)) (scalar_pmpcfg_source_base second))
    (scalar_status_operand h immediate operand) clear in
  let changed := if zero then s else scalar_pmpcfg_register_write_state second s value in
  let body := sail_xwrite changed rd writeback in
  let instruction := scalar_pmpcfg_modify_sail_insn second operand rd immediate clear in
  R_hart h s -> hart_priv h = PrivM ->
  scalar_pmpcfg_modify_csr h second operand immediate clear = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd writeback) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros addr op writeback zero value changed body instruction Hrel Hmachine Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  assert (Hold : scalar_sail_pmpcfg_packed second s =
    pack_pmpcfg_8 (csr_pmp (hart_csr h)) (scalar_pmpcfg_source_base second)).
  { apply scalar_pmpcfg_packed_agrees. exact (R_hart_pmp _ _ Hrel). }
  set (old := pack_pmpcfg_8 (csr_pmp (hart_csr h)) (scalar_pmpcfg_source_base second)).
  set (src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  assert (Hsrc : src = scalar_status_operand h immediate operand).
  { destruct immediate; [reflexivity | symmetry; exact (R_hart_xregs _ _ Hrel operand)]. }
  assert (Hwb : forall st, sail_xwrite st rd old = sail_xwrite st rd writeback).
  { intro st. unfold writeback, scalar_pmpcfg_csrrw_old.
    destruct (bool_decide (bv_unsigned rd = 0)) eqn:Hzero; [|reflexivity].
    apply bool_decide_eq_true in Hzero. apply sail_xreg_none in Hzero.
    unfold sail_xwrite. now rewrite Hzero. }
  destruct (scalar_doCSR_pmpcfg_modify_runs reject_effects s second rd src clear zero
    Hpriv) as (tdo & Hdo).
  set (generated_old := scalar_sail_pmpcfg_packed second s).
  assert (Hbody : sail_xwrite
    (if zero then s else scalar_pmpcfg_register_write_state second s
      (scalar_cause_modify_value generated_old src clear))
    rd generated_old = body).
  { unfold body, changed, generated_old, value. rewrite Hsrc, Hold.
    destruct zero; apply Hwb. }
  change (sail_run (with_registers reject_effects)
    (Sail.doCSR addr src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite (if zero then s else scalar_pmpcfg_register_write_state second s
      (scalar_cause_modify_value generated_old src clear))
      rd generated_old) tdo) in Hdo.
  rewrite Hbody in Hdo.
  assert (Hrun : exists tr, sail_run (with_registers reject_effects) (Sail.execute instruction)
    s Sail.RETIRE_SUCCESS body tr).
  { destruct immediate.
    - assert (Htest : @eq_vec 5 operand (Sail.zeros' 5) = zero).
      { unfold zero. apply Bool.eq_true_iff_eq. rewrite eq_vec_true_iff, bool_decide_eq_true.
        split; [intros ->; reflexivity | intro Hzero; apply bv_eq; exact Hzero]. }
      apply (execute_csr_imm_from_doCSR reject_effects s addr operand rd op body tdo).
      rewrite Htest. exact Hdo.
    - assert (Htest : Instances.generic_eq (ST.Regidx operand) Sail.zreg = zero)
        by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero operand).
      apply (execute_csr_reg_from_doCSR reject_effects s addr operand rd op body tdo).
      change (sail_run (with_registers reject_effects)
        (Sail.doCSR addr (sail_xread s operand) (ST.Regidx rd) op
          (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg)
            (Instances.generic_eq (ST.Regidx operand) Sail.zreg)))
        s Sail.RETIRE_SUCCESS body tdo).
      rewrite Htest. exact Hdo. }
  destruct Hrun as [tr Hrun].
  split.
  - exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - unfold body, changed. split.
    + apply R_hart_write_xreg.
      unfold scalar_pmpcfg_modify_csr in Hwrite. fold zero in Hwrite.
      destruct zero.
      * inversion Hwrite; subst cs'. replace (set_csr h (hart_csr h)) with h by (destruct h; reflexivity).
        exact Hrel.
      * exact (scalar_pmpcfg_set_hart_frame _ _ _ _ _ Hrel Hwrite).
    + rewrite xwrite_preserves_sail_nextpc. destruct zero; [reflexivity|].
      unfold sail_nextpc. now rewrite scalar_pmpcfg_register_write_state_other by reflexivity.
Qed.

