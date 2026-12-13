(** * Supervisor stimecmp access checks and zero-source reads *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv ClockBridge
  SailIrqUpdate CsrEquiv_TrapCsrs CsrEquiv_SupervisorVecSatp Sv39Equiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Lemma stimecmp_return_runs fallback s (b : bool) :
  exists tr, sail_run (with_registers fallback) (ST.returnM b) s b s tr.
Proof. exists []. exact (@SailRunRet _ (with_registers fallback) bool b s). Qed.

Local Lemma stimecmp_and_runs fallback s left right a b :
  (exists tr, sail_run (with_registers fallback) left s a s tr) ->
  (exists tr, sail_run (with_registers fallback) right s b s tr) ->
  exists tr, sail_run (with_registers fallback) (ST.Defs.and_boolM left right)
    s (a && b)%bool s tr.
Proof.
  intros [ta Ha] [tb Hb]. unfold ST.Defs.and_boolM.
  destruct a.
  - exists (ta ++ tb)%list. eapply sail_run_bind; [exact Ha | exact Hb].
  - exists (ta ++ [])%list. eapply sail_run_bind; [exact Ha | constructor].
Qed.

Local Lemma stimecmp_counteren_tm (v : word32) :
  @eq_vec 1 (Sail._get_Counteren_TM v) ('b"1") = bv_bit v 1.
Proof.
  unfold Sail._get_Counteren_TM, subrange_vec_dec.
  rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  exact (Sv39Equiv.sail_one_test_bit 32 1 v).
Qed.

Local Lemma stimecmp_menvcfg_stce (v : word64) :
  @eq_vec 1 (Sail._get_MEnvcfg_STCE v) ('b"1") = bv_bit v 63.
Proof.
  unfold Sail._get_MEnvcfg_STCE, subrange_vec_dec.
  rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  exact (Sv39Equiv.sail_one_test_bit 64 63 v).
Qed.

Local Lemma sail_supervisor_stimecmp_accessible_runs fallback h s :
  R_hart h s ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.is_stimecmp_accessible ST.Supervisor) s
    (stimecmp_accessible (hart_csr h) PrivS) s tr.
Proof.
  intros Hrel HS.
  unfold Sail.is_stimecmp_accessible, stimecmp_accessible, sstc_enabled.
  rewrite andb_comm, SailIrqUpdate.Sstc_true.
  change ((bv_bit (csr_mcounteren (hart_csr h)) 1 &&
    bv_bit (csr_menvcfg (hart_csr h)) 63)%bool)
    with (true && (true && (bv_bit (csr_mcounteren (hart_csr h)) 1 &&
    bv_bit (csr_menvcfg (hart_csr h)) 63)))%bool.
  apply stimecmp_and_runs; [exact HS |].
  apply stimecmp_and_runs; [apply stimecmp_return_runs |].
  apply stimecmp_and_runs.
  - destruct (SailPostlude.sail_read_reg_runs fallback s (ST.R_bitvector_32 ST.mcounteren))
      as [tr Hread].
    exists (tr ++ [])%list. eapply sail_run_bind; [exact Hread |].
    cbn beta. rewrite (R_me_mcounteren _ _ (R_hart_machine_extra_csrs _ _ Hrel)).
    rewrite stimecmp_counteren_tm. constructor.
  - destruct (SailPostlude.sail_read_reg_runs fallback s (ST.R_bitvector_64 ST.menvcfg))
      as [tr Hread].
    exists (tr ++ [])%list. eapply sail_run_bind; [exact Hread |].
    cbn beta. rewrite (R_me_menvcfg _ _ (R_hart_machine_extra_csrs _ _ Hrel)).
    rewrite stimecmp_menvcfg_stce. constructor.
Qed.

Theorem sail_supervisor_stimecmp_check_agrees fallback h s access :
  R_hart h s ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result sup_stimecmp_addr ST.Supervisor access) s
    (if stimecmp_accessible (hart_csr h) PrivS
     then ST.CSR_Check_OK tt else ST.CSR_Illegal tt) s tr.
Proof.
  intros Hrel HS.
  assert (Hpriv : Sail.check_CSR_priv sup_stimecmp_addr ST.Supervisor = ST.returnM true)
    by (vm_compute; reflexivity).
  assert (Haccess : Sail.check_CSR_access sup_stimecmp_addr access = true)
    by (destruct access; vm_compute; reflexivity).
  assert (Hdefined : Sail.is_CSR_accessible sup_stimecmp_addr ST.Supervisor access =
    Sail.is_stimecmp_accessible ST.Supervisor)
    by (destruct access; reflexivity).
  assert (Hstate : Sail.stateen_allows_CSR_access sup_stimecmp_addr ST.Supervisor access =
    ST.returnM true)
    by (destruct access; vm_compute; reflexivity).
  set (enabled := stimecmp_accessible (hart_csr h) PrivS).
  assert (Hcheck : exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR sup_stimecmp_addr ST.Supervisor access) s enabled s tr).
  { unfold Sail.check_CSR. rewrite Hpriv, Haccess, Hdefined, Hstate.
    eapply (stimecmp_and_runs fallback s _ _ true enabled); [apply stimecmp_return_runs |].
    eapply (stimecmp_and_runs fallback s _ _ true enabled); [apply stimecmp_return_runs |].
    replace enabled with ((enabled && true)%bool) by apply andb_true_r.
    apply stimecmp_and_runs; [now apply (sail_supervisor_stimecmp_accessible_runs fallback h) |].
    apply stimecmp_return_runs. }
  destruct Hcheck as [tr Hrun].
  unfold Sail.check_CSR_result. exists (tr ++ [])%list.
  eapply sail_run_bind; [exact Hrun |].
  destruct enabled; constructor.
Qed.

Local Lemma sail_read_stimecmp_supervisor_exact fallback s :
  ST.register_lookup sail_priv_reg s = ST.Supervisor ->
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR sup_stimecmp_addr) s (ST.register_lookup sup_stimecmp_reg s) s tr.
Proof.
  intro Hpriv.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.inVirtualPrivilege tt) (fun b =>
      if b then
        ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.vstimecmp))
          (fun w => ST.returnM (@subrange_vec_dec 64 w (Z.sub Sail.xlen 1) 0))
      else
        ST.Defs.bind (ST.Defs.read_reg sup_stimecmp_reg)
          (fun w => ST.returnM (@subrange_vec_dec 64 w (Z.sub Sail.xlen 1) 0)))) s
    (ST.register_lookup sup_stimecmp_reg s) s tr).
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as [tp Hp].
  destruct (SailPostlude.sail_read_reg_runs fallback s sup_stimecmp_reg) as [tr Hr].
  exists ((tp ++ []) ++ (tr ++ []))%list.
  eapply sail_run_bind.
  - unfold Sail.inVirtualPrivilege. eapply sail_run_bind; [exact Hp | cbn beta; constructor].
  - cbn beta. rewrite Hpriv.
    change (Sail.privLevel_is_virtual ST.Supervisor) with false.
    eapply sail_run_bind; [exact Hr |].
    cbn beta. rewrite slice_full64_xlen. constructor.
Qed.

Theorem supervisor_stimecmp_read_agrees fallback cfg irqs mtime h s :
  R_hart h s ->
  hart_priv h = PrivS ->
  stimecmp_accessible (hart_csr h) PrivS = true ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  csr_read cfg (hart_csr h) PrivS irqs mtime sup_stimecmp_addr =
    Some (csr_stimecmp (hart_csr h)) /\
  (exists check_trace, sail_run (with_registers fallback)
    (Sail.check_CSR_result sup_stimecmp_addr ST.Supervisor ST.CSRRead) s
    (ST.CSR_Check_OK tt) s check_trace) /\
  (exists read_trace, sail_run (with_registers fallback)
    (Sail.read_CSR sup_stimecmp_addr) s (csr_stimecmp (hart_csr h)) s read_trace).
Proof.
  intros Hrel Hpriv Haccess HS. split.
  - change ((if stimecmp_accessible (hart_csr h) PrivS
        then Some (csr_stimecmp (hart_csr h)) else None) = Some (csr_stimecmp (hart_csr h))).
    now rewrite Haccess.
  - split.
    + destruct (sail_supervisor_stimecmp_check_agrees fallback h s ST.CSRRead Hrel HS)
        as [tr Hrun]. rewrite Haccess in Hrun. now exists tr.
    + rewrite <- (R_hart_stimecmp h s Hrel).
      apply sail_read_stimecmp_supervisor_exact.
      rewrite (R_hart_privilege h s Hrel), Hpriv. reflexivity.
Qed.
From stdpp Require Import decidable.
From RocqVM.Base Require Import Platform.
From RocqVM.ISA Require Import Ast Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import XRegBridge CsrExecCore CsrComposition
  CsrEquiv_PlainRw CsrEquiv_DecodeMscratch ScalarAccessMachineTrapCsrRead
  ScalarAccessMachineStimecmpRead.


Local Lemma supervisor_stimecmp_doCSR_read_runs fallback h s rd op src :
  R_hart h s -> hart_priv h = PrivS ->
  stimecmp_accessible (hart_csr h) PrivS = true ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR sup_stimecmp_addr src (ST.Regidx rd) op ST.CSRRead)
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (scalar_stimecmp_lookup s)) tr.
Proof.
  intros Hrel Hsource_priv Haccess HS.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Supervisor).
  { rewrite (R_hart_privilege h s Hrel), Hsource_priv. reflexivity. }
  destruct (sail_supervisor_stimecmp_check_agrees fallback h s ST.CSRRead Hrel HS)
    as [tc Hc].
  rewrite Haccess in Hc.
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as [tp Hp].
  destruct (sail_read_stimecmp_supervisor_exact fallback s Hpriv) as [tr Hr].
  destruct (sail_wX_bits_runs fallback s rd (scalar_stimecmp_lookup s)) as [tw Hw].
  exists (tp ++ tc ++ tp ++ tr ++ tw ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  eapply sail_run_bind; [exact Hc |].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  rewrite ext_check_CSR_true, sail_not_true.
  cbn beta iota zeta. rewrite ScalarAccessMachineStimecmpRead.machine_stimecmp_addr_not_mip,
    ScalarAccessMachineStimecmpRead.machine_stimecmp_addr_not_sip.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hr |].
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |]. constructor.
Qed.

Theorem sail_execute_supervisor_stimecmp_read fallback h s rd immediate clear :
  R_hart h s -> hart_priv h = PrivS ->
  stimecmp_accessible (hart_csr h) PrivS = true ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (machine_stimecmp_read_insn rd immediate clear))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (scalar_stimecmp_lookup s)) tr.
Proof.
  intros Hrel Hpriv Haccess HS.
  unfold machine_stimecmp_read_insn, machine_trap_csr_read_op, sail_csr_decoded.
  destruct immediate.
  - destruct (supervisor_stimecmp_doCSR_read_runs fallback h s rd
      (if clear then ST.CSRRC else ST.CSRRS) (@Sail.zero_extend' 5 64 rvc_x0) Hrel Hpriv Haccess HS) as [tr Hrun].
    destruct clear;
      [exact (execute_csr_imm_from_doCSR fallback s sup_stimecmp_addr rvc_x0 rd ST.CSRRC _ tr Hrun)
      |exact (execute_csr_imm_from_doCSR fallback s sup_stimecmp_addr rvc_x0 rd ST.CSRRS _ tr Hrun)].
  - destruct (supervisor_stimecmp_doCSR_read_runs fallback h s rd
      (if clear then ST.CSRRC else ST.CSRRS) (sail_xread s rvc_x0) Hrel Hpriv Haccess HS) as [tr Hrun].
    destruct clear;
      [exact (execute_csr_reg_from_doCSR fallback s sup_stimecmp_addr rvc_x0 rd ST.CSRRC _ tr Hrun)
      |exact (execute_csr_reg_from_doCSR fallback s sup_stimecmp_addr rvc_x0 rd ST.CSRRS _ tr Hrun)].
Qed.

Theorem supervisor_stimecmp_read_source_retires `{FloatOps} cfg irqs mtime h txns raw tlb ic
    rd immediate clear :
  hart_priv h = PrivS ->
  stimecmp_accessible (hart_csr h) PrivS = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (machine_stimecmp_read_source_insn rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (csr_stimecmp (hart_csr h)))
      (bv_add_Z (hart_pc h) 4)).
Proof.
  intros Hpriv Haccess Hwait Hnone Hfetch.
  replace (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (csr_stimecmp (hart_csr h)))
    (bv_add_Z (hart_pc h) 4))
  with (retire_csr_to (hart_csr h) sup_stimecmp_addr false
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) (hart_csr h)) rd (csr_stimecmp (hart_csr h)))
    (bv_add_Z (hart_pc h) 4)).
  2: { unfold retire_to, retire_csr_to, bump_counters, write_xreg.
       destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  eapply StepUsing_CSR with (op := machine_trap_csr_read_source_op clear)
    (ins := machine_stimecmp_read_source_insn rd immediate clear)
    (rd := rd) (src_v := if immediate then zext64 rvc_x0 else read_xreg h rvc_x0)
    (do_write := false) (old_v := csr_stimecmp (hart_csr h)) (cs' := hart_csr h).
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold machine_stimecmp_read_source_insn, machine_trap_csr_read_source_op.
    destruct immediate, clear; [right | right | left | left]; exists rvc_x0; repeat split.
  - destruct clear; rewrite Hpriv;
      change ((if stimecmp_accessible (hart_csr h) PrivS then
        Some (csr_stimecmp (hart_csr h)) else None) = Some (csr_stimecmp (hart_csr h)));
      now rewrite Haccess.
  - destruct clear, immediate; reflexivity.
Qed.

From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import PrivEquiv_MretSret.

Theorem sail_supervisor_stimecmp_check_agrees_configured fallback h s access :
  R_hart h s ->
  ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa ->
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result sup_stimecmp_addr ST.Supervisor access) s
    (if stimecmp_accessible (hart_csr h) PrivS
     then ST.CSR_Check_OK tt else ST.CSR_Illegal tt) s tr.
Proof.
  intros Hrel Hmisa.
  apply (sail_supervisor_stimecmp_check_agrees fallback h s access Hrel).
  apply sail_misa_s_enabled_run. rewrite Hmisa. reflexivity.
Qed.
