(** * Machine reads of senvcfg through the four zero-source CSR encodings *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge ClockBridge
  CsrExecCore CsrComposition CsrEquiv_PlainRw CsrEquiv_TrapCsrs CsrEquiv_DecodeMscratch.

From RocqVMProofs.SailEquiv Require Import CsrEquiv_SupervisorVecSatp ScalarAccessMachineTrapCsrRead
  PrivEquiv_MretSret IrqEquivMtiComposition CsrEquiv_SupervisorRw.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_senvcfg_lookup s : word64 := ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s.

Definition machine_senvcfg_read_source_insn rd immediate clear : Instr :=
  let op := machine_trap_csr_read_source_op clear in
  if immediate : bool then I_CSRImm op rd rvc_x0 sup_senvcfg_addr
  else I_CSRReg op rd rvc_x0 sup_senvcfg_addr.

Definition machine_senvcfg_read_insn rd immediate clear :=
  sail_csr_decoded sup_senvcfg_addr rvc_x0 rd immediate (machine_trap_csr_read_op clear).

Definition machine_senvcfg_read_word rd immediate clear :=
  encode_csr_raw sup_senvcfg_addr rvc_x0 rd immediate (machine_trap_csr_read_op clear).

Local Lemma machine_senvcfg_addr_not_mip :
  @eq_vec 12 sup_senvcfg_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false.
Proof. reflexivity. Qed.

Local Lemma machine_senvcfg_addr_not_sip :
  @eq_vec 12 sup_senvcfg_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false.
Proof. reflexivity. Qed.

Local Lemma senvcfg_and_true_runs fallback s m n :
  (exists tm, sail_run (with_registers fallback) m s true s tm) ->
  (exists tn, sail_run (with_registers fallback) n s true s tn) ->
  exists tr, sail_run (with_registers fallback) (ST.Defs.and_boolM m n) s true s tr.
Proof.
  intros (tm & Hm) (tn & Hn).
  unfold ST.Defs.and_boolM. exists (tm ++ tn)%list.
  eapply sail_run_bind; [exact Hm | exact Hn].
Qed.

Local Lemma machine_senvcfg_check_runs fallback s :
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result sup_senvcfg_addr ST.Machine ST.CSRRead) s (ST.CSR_Check_OK tt) s tr.
Proof.
  intro HS.
  assert (Hpriv : Sail.check_CSR_priv sup_senvcfg_addr ST.Machine = ST.returnM true)
    by (vm_compute; reflexivity).
  assert (Haccess : Sail.check_CSR_access sup_senvcfg_addr ST.CSRRead = true)
    by (vm_compute; reflexivity).
  assert (Hdefined : Sail.is_CSR_accessible sup_senvcfg_addr ST.Machine ST.CSRRead =
    ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_S) (ST.returnM true))
    by reflexivity.
  assert (Hstate : Sail.stateen_allows_CSR_access sup_senvcfg_addr ST.Machine ST.CSRRead =
    ST.returnM true)
    by (vm_compute; reflexivity).
  assert (Hret : exists tr, sail_run (with_registers fallback) (ST.returnM true) s true s tr).
  { exists []. exact (@SailRunRet _ (with_registers fallback) bool true s). }
  assert (Hcheck : exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR sup_senvcfg_addr ST.Machine ST.CSRRead) s true s tr).
  { unfold Sail.check_CSR. rewrite Hpriv, Haccess, Hdefined, Hstate.
    apply senvcfg_and_true_runs; [exact Hret |].
    apply senvcfg_and_true_runs; [exact Hret |].
    apply senvcfg_and_true_runs; [|exact Hret].
    apply senvcfg_and_true_runs; assumption. }
  destruct Hcheck as [tr Hrun].
  unfold Sail.check_CSR_result. exists (tr ++ [])%list.
  eapply sail_run_bind; [exact Hrun | constructor].
Qed.

Local Lemma zero_senvcfg_sse (word : word64) :
  bv_bit word 3 = false ->
  Sail._get_SEnvcfg_SSE word = Z_to_bv 1 0.
Proof.
  intro Hclear.
  unfold Sail._get_SEnvcfg_SSE, subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx.
  rewrite !MachineWord.cast_idx_refl.
  change (bv_extract 3 1 word = Z_to_bv 1 0).
  apply bv1_eq_of_bit. rewrite bv_bit_extract_gen by lia.
  now rewrite N.add_0_r, Hclear.
Qed.

Local Lemma keep_clear_senvcfg_sse (word : word64) :
  bv_bit word 3 = false ->
  Sail._update_SEnvcfg_SSE word (Z_to_bv 1 0) = word.
Proof.
  intro Hclear.
  unfold Sail._update_SEnvcfg_SSE, update_subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx.
  rewrite !MachineWord.cast_idx_refl.
  change (MachineWord.update_slice word 3%N (Z_to_bv 1 0) = word).
  rewrite (update_slice_eq_bv_set_field word 3%N 1%N) by lia.
  apply bv64_eq_by_testbit. intros j Hj.
  rewrite bv_bit_bv_set_field by lia.
  destruct (N.leb_spec 3 j); destruct (N.ltb_spec j (3 + 1)%N); try reflexivity.
  replace j with 3%N by lia.
  now rewrite Hclear.
Qed.

Local Lemma senvcfg_and_zero_l (w : mword 1) :
  @and_vec 1 (Z_to_bv 1 0) w = Z_to_bv 1 0.
Proof.
  unfold and_vec, word_binop, MachineWord.and.
  change (bv_and (Z_to_bv 1 0) w = Z_to_bv 1 0).
  apply bv_eq. rewrite bv_and_unsigned. change (Z.land 0 (bv_unsigned w) = 0).
  apply Z.land_0_l.
Qed.

Local Lemma senvcfg_and_zero_r (w : mword 1) :
  @and_vec 1 w (Z_to_bv 1 0) = Z_to_bv 1 0.
Proof.
  unfold and_vec, word_binop, MachineWord.and.
  change (bv_and w (Z_to_bv 1 0) = Z_to_bv 1 0).
  apply bv_eq. rewrite bv_and_unsigned. change (Z.land (bv_unsigned w) 0 = 0).
  apply Z.land_0_r.
Qed.

Theorem sail_read_senvcfg_machine_exact fallback s :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  bv_bit (scalar_senvcfg_lookup s) 3 = false ->
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR sup_senvcfg_addr) s (scalar_senvcfg_lookup s) s tr.
Proof.
  intros Hpriv Hclear. apply sail_read_senvcfg_exact.
  unfold Sail.read_senvcfg, Sail.inVirtualPrivilege.
  eexists. do 4 (eapply SailRunNext; [reflexivity |]).
  change (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = ST.Machine) in Hpriv.
  rewrite Hpriv.
  rewrite privLevel_is_virtual_machine.
  try rewrite bind_returnM_m.
  cbn beta iota zeta.
  match goal with
  | |- sail_run _ ?computation _ _ _ _ =>
      change computation with (ST.returnM (Sail._update_SEnvcfg_SSE (scalar_senvcfg_lookup s)
        (@and_vec 1
          (Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s))
          (@and_vec 1 (Sail._get_SEnvcfg_SSE (scalar_senvcfg_lookup s)) (Z_to_bv 1 1)))))
  end.
  rewrite (zero_senvcfg_sse _ Hclear).
  repeat first [rewrite senvcfg_and_zero_l | rewrite senvcfg_and_zero_r].
  rewrite (keep_clear_senvcfg_sse _ Hclear).
  exact (@SailRunRet _ (with_registers fallback) word64 (scalar_senvcfg_lookup s) s).
Qed.

Local Lemma machine_senvcfg_doCSR_read_runs fallback s rd op src :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  bv_bit (scalar_senvcfg_lookup s) 3 = false ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR sup_senvcfg_addr src (ST.Regidx rd) op ST.CSRRead)
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (scalar_senvcfg_lookup s)) tr.
Proof.
  intros Hpriv Hclear HS.
  destruct (machine_senvcfg_check_runs fallback s HS) as [tc Hc].
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as [tp Hp].
  destruct (sail_read_senvcfg_machine_exact fallback s Hpriv Hclear) as [tr Hr].
  destruct (sail_wX_bits_runs fallback s rd (scalar_senvcfg_lookup s)) as [tw Hw].
  exists (tp ++ tc ++ tp ++ tr ++ tw ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  eapply sail_run_bind; [exact Hc |].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  rewrite ext_check_CSR_true, sail_not_true.
  cbn beta iota zeta. rewrite machine_senvcfg_addr_not_mip, machine_senvcfg_addr_not_sip.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hr |].
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |]. constructor.
Qed.

Theorem sail_execute_machine_senvcfg_read fallback s rd immediate clear :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  bv_bit (scalar_senvcfg_lookup s) 3 = false ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (machine_senvcfg_read_insn rd immediate clear))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (scalar_senvcfg_lookup s)) tr.
Proof.
  intros Hpriv Hclear HS. unfold machine_senvcfg_read_insn, machine_trap_csr_read_op, sail_csr_decoded.
  destruct immediate.
  - destruct (machine_senvcfg_doCSR_read_runs fallback s rd
      (if clear then ST.CSRRC else ST.CSRRS) (@Sail.zero_extend' 5 64 rvc_x0) Hpriv Hclear HS) as [tr Hrun].
    destruct clear;
      [exact (execute_csr_imm_from_doCSR fallback s sup_senvcfg_addr rvc_x0 rd ST.CSRRC _ tr Hrun)
      |exact (execute_csr_imm_from_doCSR fallback s sup_senvcfg_addr rvc_x0 rd ST.CSRRS _ tr Hrun)].
  - destruct (machine_senvcfg_doCSR_read_runs fallback s rd
      (if clear then ST.CSRRC else ST.CSRRS) (sail_xread s rvc_x0) Hpriv Hclear HS) as [tr Hrun].
    destruct clear;
      [exact (execute_csr_reg_from_doCSR fallback s sup_senvcfg_addr rvc_x0 rd ST.CSRRC _ tr Hrun)
      |exact (execute_csr_reg_from_doCSR fallback s sup_senvcfg_addr rvc_x0 rd ST.CSRRS _ tr Hrun)].
Qed.

Theorem machine_senvcfg_read_source_retires `{FloatOps} cfg irqs mtime h txns raw tlb ic
    rd immediate clear :
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (machine_senvcfg_read_source_insn rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (csr_senvcfg (hart_csr h)))
      (bv_add_Z (hart_pc h) 4)).
Proof.
  intros Hpriv Hwait Hnone Hfetch.
  replace (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (csr_senvcfg (hart_csr h)))
    (bv_add_Z (hart_pc h) 4))
  with (retire_csr_to (hart_csr h) sup_senvcfg_addr false
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) (hart_csr h)) rd (csr_senvcfg (hart_csr h)))
    (bv_add_Z (hart_pc h) 4)).
  2: { unfold retire_to, retire_csr_to, bump_counters, write_xreg.
       destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  eapply StepUsing_CSR with (op := machine_trap_csr_read_source_op clear)
    (ins := machine_senvcfg_read_source_insn rd immediate clear)
    (rd := rd) (src_v := if immediate then zext64 rvc_x0 else read_xreg h rvc_x0)
    (do_write := false) (old_v := csr_senvcfg (hart_csr h)) (cs' := hart_csr h).
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold machine_senvcfg_read_source_insn, machine_trap_csr_read_source_op.
    destruct immediate, clear; [right | right | left | left]; exists rvc_x0; repeat split.
  - destruct clear; rewrite Hpriv; reflexivity.
  - destruct clear, immediate; reflexivity.
Qed.
