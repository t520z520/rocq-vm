(** * Paired hart instruction bodies for indexed machine PMP addresses CSRRS/CSRRC *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  XRegBridge PCBridge ClockBridge FenceEquiv MachineRegisterEquiv CsrExecCore
  CsrEquiv_PlainRw CsrEquiv_DecodeMscratch CsrComposition ScalarAccessLoadState
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  MisaPreservation ScalarAccessMscratchWriteback ScalarAccessMachineStatusWriteHart
  ScalarAccessCauseModify ScalarAccessCauseModifySource
  ScalarAccessCsrDecodeComplete ScalarAccessCsrDecodeSymbolicComplete
  PmpEquivTor ScalarAccessPmpaddrWriteExact ScalarAccessPmpaddrWriteProjection
  ScalarAccessPmpaddrWriteRelation
  ScalarAccessPmpaddrIndexedCsr ScalarAccessPmpaddrIndexedWriteBody.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_pmpaddr_indexed_modify_source_insn index operand rd immediate clear : Instr :=
  let addr := scalar_pmpaddr_indexed_csr index in
  let op := scalar_cause_modify_source_op clear in
  if immediate : bool then I_CSRImm op rd operand addr else I_CSRReg op rd operand addr.

Definition scalar_pmpaddr_indexed_modify_word index operand rd immediate clear :=
  encode_csr_raw (scalar_pmpaddr_indexed_csr index) operand rd immediate (scalar_cause_modify_op clear).

Definition scalar_pmpaddr_indexed_modify_sail_insn index operand rd immediate clear :=
  sail_csr_decoded (scalar_pmpaddr_indexed_csr index) operand rd immediate (scalar_cause_modify_op clear).

Theorem scalar_pmpaddr_indexed_modify_decode_iff word index operand rd immediate clear :
  decode32 word = Some (scalar_pmpaddr_indexed_modify_source_insn index operand rd immediate clear) <->
  word = scalar_pmpaddr_indexed_modify_word index operand rd immediate clear.
Proof.
  set (addr := scalar_pmpaddr_indexed_csr index).
  set (op := scalar_cause_modify_op clear).
  assert (Hsource : scalar_pmpaddr_indexed_modify_source_insn index operand rd immediate clear =
    if immediate then I_CSRImm (vm_csrop op) rd operand addr else I_CSRReg (vm_csrop op) rd operand addr).
  { destruct immediate, clear; reflexivity. }
  rewrite Hsource.
  destruct immediate.
  - change (decode32 word = Some (I_CSRImm (vm_csrop op) rd operand addr) <->
      word = encode_csr_imm addr operand rd op).
    split; [apply scalar_decoded_csrimm_is_encoded | intros ->; apply vm_decode_csr_imm].
  - change (decode32 word = Some (I_CSRReg (vm_csrop op) rd operand addr) <->
      word = encode_csr_reg addr operand rd op).
    split; [apply scalar_decoded_csrreg_is_encoded | intros ->; apply vm_decode_csr_reg].
Qed.

Theorem sail_decode_pmpaddr_indexed_modify_exact index operand rd immediate clear :
  Sail.ext_decode (scalar_pmpaddr_indexed_modify_word index operand rd immediate clear) =
    ST.returnM (scalar_pmpaddr_indexed_modify_sail_insn index operand rd immediate clear).
Proof. apply scalar_sail_decode_csr_symbolic. Qed.

Definition scalar_pmpaddr_indexed_modify_csr h index (Hindex : (index < 16)%nat)
    operand immediate clear : option CsrState :=
  if bool_decide (bv_unsigned operand = 0) then Some (hart_csr h)
  else csr_write (hart_csr h) PrivM (scalar_pmpaddr_indexed_csr index)
    (scalar_cause_modify_value (pmp_addr (csr_pmp (hart_csr h)) (Fin.of_nat_lt Hindex))
      (scalar_status_operand h immediate operand) clear).

Lemma scalar_pmpaddr_indexed_modify_csr_available h index Hindex operand immediate clear :
  exists cs', scalar_pmpaddr_indexed_modify_csr h index Hindex operand immediate clear = Some cs'.
Proof.
  unfold scalar_pmpaddr_indexed_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - exists (hart_csr h). reflexivity.
  - now apply scalar_pmpaddr_indexed_source_write_available.
Qed.

Lemma scalar_pmpaddr_indexed_modify_csr_frame h index Hindex operand immediate clear cs' :
  scalar_pmpaddr_indexed_modify_csr h index Hindex operand immediate clear = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit (hart_csr h) /\
  csr_mip_sw cs' = csr_mip_sw (hart_csr h) /\ sstc_enabled cs' = sstc_enabled (hart_csr h).
Proof.
  unfold scalar_pmpaddr_indexed_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. repeat split.
  - intro Hwrite.
    destruct (scalar_pmpaddr_indexed_csr_write_frame _ _ _ _ Hindex Hwrite) as (_ & Hframe).
    exact Hframe.
Qed.

Theorem scalar_pmpaddr_indexed_modify_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic index (Hindex : (index < 16)%nat) operand rd immediate clear cs' :
  let addr := scalar_pmpaddr_indexed_csr index in
  let old := pmp_addr (csr_pmp (hart_csr h)) (Fin.of_nat_lt Hindex) in
  let writeback := scalar_pmpaddr_indexed_csrrw_old index Hindex h rd in
  let h_read := set_icache (set_tlb h tlb) ic in
  let next := bv_add_Z (hart_pc h) 4 in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_pmpaddr_indexed_modify_csr h index Hindex operand immediate clear = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw
    (Some (scalar_pmpaddr_indexed_modify_source_insn index operand rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_csr h_read cs') rd writeback) next).
Proof.
  intros addr old writeback h_read next Hpriv Hwait Hnone Hwrite Hfetch.
  assert (Hmask : write_xreg (set_csr h_read cs') rd writeback = write_xreg (set_csr h_read cs') rd old).
  { unfold writeback, scalar_pmpaddr_indexed_csrrw_old, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  rewrite Hmask.
  set (h_write := write_xreg (set_csr h_read cs') rd old).
  set (do_write := negb (bool_decide (bv_unsigned operand = 0))).
  assert (Hretire : retire_csr_to (hart_csr h) addr do_write h_write next = retire_to h_write next).
  { pose proof (proj1 (scalar_pmpaddr_indexed_modify_csr_frame _ _ _ _ _ _ _ Hwrite)) as Hcount.
    unfold retire_csr_to, retire_to, bump_counters, h_write.
    rewrite MisaPreservation.write_xreg_preserves_csr.
    cbn [set_csr hart_csr]. rewrite <- Hcount.
    assert (Hnot_minstret : bool_decide (bv_unsigned addr = 0xB02) = false).
    { unfold addr. do 16 (destruct index as [|index]; [reflexivity|]). lia. }
    rewrite Hnot_minstret. now destruct do_write. }
  assert (Hlatch : (if do_write then csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs'
    else cs') = cs').
  { destruct do_write; [|reflexivity].
    unfold addr. do 16 (destruct index as [|index]; [reflexivity|]). lia. }
  rewrite <- Hretire. unfold h_write.
  replace cs' with (if do_write then csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs'
    else cs') at 1 by exact Hlatch.
  eapply StepUsing_CSR with (op := scalar_cause_modify_source_op clear)
    (ins := scalar_pmpaddr_indexed_modify_source_insn index operand rd immediate clear)
    (rd := rd) (src_v := scalar_status_operand h immediate operand) (do_write := do_write)
    (old_v := old) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold scalar_pmpaddr_indexed_modify_source_insn, scalar_status_operand, scalar_cause_modify_source_op.
    destruct immediate, clear; [right | right | left | left]; exists operand; repeat split.
  - unfold scalar_cause_modify_source_op, old.
    destruct clear; rewrite Hpriv; apply scalar_pmpaddr_indexed_source_read.
  - unfold do_write, scalar_cause_modify_source_op.
    unfold scalar_pmpaddr_indexed_modify_csr, scalar_cause_modify_value in Hwrite.
    destruct (bool_decide (bv_unsigned operand = 0)); destruct clear;
      cbn [negb] in *; try (inversion Hwrite; reflexivity); now rewrite Hpriv.
Qed.

Theorem scalar_doCSR_pmpaddr_indexed_modify_runs fallback s index rd src clear (zero : bool) :
  let addr := scalar_pmpaddr_indexed_csr index in
  let old := sail_pmpaddr s (Z.of_nat index) in
  let op := scalar_cause_modify_op clear in
  let value := scalar_cause_modify_value old src clear in
  let changed := if zero then s else scalar_sail_pmpaddr_write_state s (Z.of_nat index) value in
  (index < 16)%nat ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR addr src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite changed rd old) tr.
Proof.
  intros addr old op value changed Hindex Hpriv.
  assert (H344 : @eq_vec 12 addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false).
  { unfold addr. do 16 (destruct index as [|index]; [reflexivity|]). lia. }
  assert (H144 : @eq_vec 12 addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false).
  { unfold addr. do 16 (destruct index as [|index]; [reflexivity|]). lia. }
  pose proof (sail_pmpaddr_indexed_csr_machine_check index) as Hcheck.
  fold addr in Hcheck.
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as (tp & Hp).
  destruct (sail_pmpaddr_indexed_csr_read_exact fallback s index Hindex) as (tr & Hr).
  fold addr old in Hr.
  destruct (sail_wX_bits_runs fallback changed rd old) as (tx & Hx).
  assert (Htype : Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero =
      if zero then ST.CSRRead else ST.CSRReadWrite).
  { unfold op, scalar_cause_modify_op. destruct clear, zero; reflexivity. }
  rewrite Htype. unfold Sail.doCSR.
  destruct zero.
  - exists (tp ++ tp ++ tr ++ tx ++ [])%list.
    eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, Hcheck, bind_returnM_m by exact Hindex.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta. rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hx | constructor].
  - destruct (sail_pmpaddr_indexed_csr_write_exact fallback s index value Hindex) as (tw & Hw).
    fold addr in Hw.
    exists (tp ++ tp ++ tr ++ tw ++ tx ++ [])%list.
    eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, Hcheck, bind_returnM_m by exact Hindex.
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

Theorem scalar_sail_pmpaddr_indexed_modify_hart_body board mem h s index (Hindex : (index < 16)%nat) (operand rd : reg_id) immediate clear cs' :
  let addr := scalar_pmpaddr_indexed_csr index in
  let op := scalar_cause_modify_op clear in
  let old := pmp_addr (csr_pmp (hart_csr h)) (Fin.of_nat_lt Hindex) in
  let value := scalar_cause_modify_value old (scalar_status_operand h immediate operand) clear in
  let writeback := scalar_pmpaddr_indexed_csrrw_old index Hindex h rd in
  let zero := bool_decide (bv_unsigned operand = 0) in
  let changed := if zero then s else scalar_sail_pmpaddr_write_state s (Z.of_nat index) value in
  let body := sail_xwrite changed rd writeback in
  let instruction := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate op in
  R_hart h s -> hart_priv h = PrivM ->
  (index = 15%nat -> bv_unsigned operand <> 0 ->
    Sail.pmpTORLocked (sail_pmpcfg s 16) = false) ->
  scalar_pmpaddr_indexed_modify_csr h index Hindex operand immediate clear = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd writeback) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros addr op old value writeback zero changed body instruction Hrel Hmachine Htail Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  assert (Hold : sail_pmpaddr s (Z.of_nat index) = old).
  { unfold old. symmetry. apply (scalar_pmpaddr_at_of_nat _ _ index Hindex). exact (R_hart_pmp _ _ Hrel). }
  set (src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  assert (Hsrc : src = scalar_status_operand h immediate operand).
  { destruct immediate; [reflexivity | symmetry; exact (R_hart_xregs _ _ Hrel operand)]. }
  assert (Hwb : forall st, sail_xwrite st rd old = sail_xwrite st rd writeback).
  { intro st. unfold writeback, scalar_pmpaddr_indexed_csrrw_old.
    destruct (bool_decide (bv_unsigned rd = 0)) eqn:Hzero; [|reflexivity].
    apply bool_decide_eq_true in Hzero. apply sail_xreg_none in Hzero.
    unfold sail_xwrite. now rewrite Hzero. }
  destruct (scalar_doCSR_pmpaddr_indexed_modify_runs reject_effects s index rd src clear zero
    Hindex Hpriv) as (tdo & Hdo).
  cbn zeta in Hdo. rewrite Hold in Hdo.
  assert (Hbody : sail_xwrite
    (if zero then s else scalar_sail_pmpaddr_write_state s (Z.of_nat index)
      (scalar_cause_modify_value old src clear)) rd old = body).
  { unfold body, changed, value. now rewrite Hsrc, Hwb. }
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
      unfold scalar_pmpaddr_indexed_modify_csr in Hwrite. fold zero in Hwrite.
      destruct zero eqn:Hzero.
      * inversion Hwrite; subst cs'. replace (set_csr h (hart_csr h)) with h by (destruct h; reflexivity).
        exact Hrel.
      * apply (scalar_pmpaddr_indexed_set_hart_frame h s value cs' index Hindex Hrel).
        -- intro Hlast. apply Htail; [exact Hlast|].
           unfold zero in Hzero. now apply bool_decide_eq_false_1 in Hzero.
        -- exact Hwrite.
    + rewrite xwrite_preserves_sail_nextpc. destruct zero; [reflexivity|].
      unfold sail_nextpc. rewrite scalar_sail_pmpaddr_write_lookup_other by reflexivity.
      reflexivity.
Qed.
