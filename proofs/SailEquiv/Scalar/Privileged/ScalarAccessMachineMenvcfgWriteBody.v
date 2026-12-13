(** * Machine menvcfg access, exact read and CSRRW/CSRRWI execute *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge
  HartStateEquiv XRegBridge CsrEquiv_TrapCsrs CsrEquiv_DecodeMscratch
  CsrEquiv_SupervisorVecSatp CsrExecCore CsrComposition MisaPreservation
  ScalarAccessMscratchWriteback ScalarAccessMachineSenvcfgRead ScalarAccessMenvcfgWriteMask
  PrivEquiv_MretSret.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_menvcfg_operand h (immediate : bool) (operand : reg_id) : word64 :=
  if immediate then zext64 operand else read_xreg h operand.

Definition scalar_menvcfg_source_insn operand rd (immediate : bool) : Instr :=
  if immediate then I_CSRImm CsrRW rd operand scalar_menvcfg_addr
  else I_CSRReg CsrRW rd operand scalar_menvcfg_addr.

Definition scalar_menvcfg_sail_insn operand rd immediate :=
  sail_csr_decoded scalar_menvcfg_addr operand rd immediate ST.CSRRW.

Definition scalar_csrrw_menvcfg_old h (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
  else csr_menvcfg (hart_csr h).

Definition scalar_menvcfg_sail_src s (immediate : bool) (operand : reg_id) : word64 :=
  if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand.

Definition scalar_menvcfg_sail_old s (rd : reg_id) : word64 :=
  if Instances.generic_eq (ST.Regidx rd) Sail.zreg
  then Sail.zeros' 64 else ST.register_lookup scalar_menvcfg_reg s.

Theorem sail_read_menvcfg_exact fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR scalar_menvcfg_addr) s (ST.register_lookup scalar_menvcfg_reg s) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg scalar_menvcfg_reg)
      (fun w => ST.returnM (@subrange_vec_dec 64 w (Z.sub Sail.xlen 1) 0)))
    s (ST.register_lookup scalar_menvcfg_reg s) s tr).
  destruct (SailPostlude.sail_read_reg_runs fallback s scalar_menvcfg_reg) as [tr Hread].
  exists (tr ++ [])%list.
  eapply sail_run_bind; [exact Hread |].
  cbn beta. rewrite slice_full64_xlen. constructor.
Qed.

Lemma scalar_read_menvcfg_machine cfg cs irqs mtime :
  csr_read cfg cs PrivM irqs mtime scalar_menvcfg_addr = Some (csr_menvcfg cs).
Proof. reflexivity. Qed.

Theorem sail_machine_menvcfg_check_runs fallback s access :
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_U) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result scalar_menvcfg_addr ST.Machine access) s
    (ST.CSR_Check_OK tt) s tr.
Proof.
  intro HU.
  assert (Hpriv : Sail.check_CSR_priv scalar_menvcfg_addr ST.Machine = ST.returnM true)
    by (vm_compute; reflexivity).
  assert (Haccess : Sail.check_CSR_access scalar_menvcfg_addr access = true)
    by (destruct access; vm_compute; reflexivity).
  assert (Hdefined : Sail.is_CSR_accessible scalar_menvcfg_addr ST.Machine access =
    ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_U) (ST.returnM true))
    by (destruct access; reflexivity).
  assert (Hstate : Sail.stateen_allows_CSR_access scalar_menvcfg_addr ST.Machine access =
    ST.returnM true)
    by (destruct access; vm_compute; reflexivity).
  assert (Hret : exists tr, sail_run (with_registers fallback) (ST.returnM true) s true s tr).
  { exists []. exact (@SailRunRet _ (with_registers fallback) bool true s). }
  assert (Hcheck : exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR scalar_menvcfg_addr ST.Machine access) s true s tr).
  { unfold Sail.check_CSR. rewrite Hpriv, Haccess, Hdefined, Hstate.
    apply ScalarAccessMachineSenvcfgRead.senvcfg_and_true_runs; [exact Hret |].
    apply ScalarAccessMachineSenvcfgRead.senvcfg_and_true_runs; [exact Hret |].
    apply ScalarAccessMachineSenvcfgRead.senvcfg_and_true_runs; [|exact Hret].
    apply ScalarAccessMachineSenvcfgRead.senvcfg_and_true_runs; assumption. }
  destruct Hcheck as [tr Hrun].
  unfold Sail.check_CSR_result. exists (tr ++ [])%list.
  eapply sail_run_bind; [exact Hrun | constructor].
Qed.

Corollary sail_machine_menvcfg_check_configured fallback s access :
  ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa ->
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result scalar_menvcfg_addr ST.Machine access) s
    (ST.CSR_Check_OK tt) s tr.
Proof.
  intro Hmisa. apply sail_machine_menvcfg_check_runs, sail_misa_u_enabled_run.
  rewrite Hmisa. reflexivity.
Qed.

Local Lemma scalar_menvcfg_addr_not_mip :
  @eq_vec 12 scalar_menvcfg_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false.
Proof. reflexivity. Qed.

Local Lemma scalar_menvcfg_addr_not_sip :
  @eq_vec 12 scalar_menvcfg_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false.
Proof. reflexivity. Qed.

Local Lemma scalar_menvcfg_write_runs fallback s value :
  scalar_menvcfg_fiom_stce_only (ST.register_lookup scalar_menvcfg_reg s) ->
  exists f tr, sail_run (with_registers fallback)
    (Sail.write_CSR scalar_menvcfg_addr value) s (@Values.Ok word64 unit f)
    (ST.register_set scalar_menvcfg_reg (bv_and value menvcfg_writable_mask) s) tr.
Proof.
  intro Hguard. exists (bv_and value menvcfg_writable_mask).
  now apply sail_write_menvcfg_fiom_stce_exact.
Qed.

Theorem scalar_doCSR_menvcfg_csrrw_runs fallback s rd src src_zero :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  scalar_menvcfg_fiom_stce_only (ST.register_lookup scalar_menvcfg_reg s) ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_U) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR scalar_menvcfg_addr src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) src_zero))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite (ST.register_set scalar_menvcfg_reg (bv_and src menvcfg_writable_mask) s)
      rd (scalar_menvcfg_sail_old s rd)) tr.
Proof.
  intros Hpriv Hguard HU.
  destruct (doCSR_sup_csrrw_machine scalar_menvcfg_addr ST.menvcfg
    (fun _ value => bv_and value menvcfg_writable_mask) fallback s rd src src_zero
    (ST.register_lookup scalar_menvcfg_reg s) Hpriv
    scalar_menvcfg_addr_not_mip scalar_menvcfg_addr_not_sip
    (fun access => sail_machine_menvcfg_check_runs fallback s access HU)
    (sail_read_menvcfg_exact fallback s)
    (fun value => scalar_menvcfg_write_runs fallback s value Hguard)) as [tr Hrun].
  exists tr. unfold scalar_menvcfg_sail_old.
  destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg); exact Hrun.
Qed.

Theorem sail_execute_machine_menvcfg_csrrw fallback s operand rd immediate :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  scalar_menvcfg_fiom_stce_only (ST.register_lookup scalar_menvcfg_reg s) ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_U) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (scalar_menvcfg_sail_insn operand rd immediate))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite
      (ST.register_set scalar_menvcfg_reg
        (bv_and (scalar_menvcfg_sail_src s immediate operand) menvcfg_writable_mask) s)
      rd (scalar_menvcfg_sail_old s rd)) tr.
Proof.
  intros Hpriv Hguard HU. destruct immediate.
  - destruct (scalar_doCSR_menvcfg_csrrw_runs fallback s rd (@Sail.zero_extend' 5 64 operand)
      (@eq_vec 5 operand (Sail.zeros' 5)) Hpriv Hguard HU) as [tr Hrun].
    exact (execute_csr_imm_from_doCSR fallback s scalar_menvcfg_addr operand rd ST.CSRRW _ tr Hrun).
  - destruct (scalar_doCSR_menvcfg_csrrw_runs fallback s rd (sail_xread s operand)
      (Instances.generic_eq (ST.Regidx operand) Sail.zreg) Hpriv Hguard HU) as [tr Hrun].
    exact (execute_csr_reg_from_doCSR fallback s scalar_menvcfg_addr operand rd ST.CSRRW _ tr Hrun).
Qed.

Theorem sail_execute_machine_menvcfg_csrrw_agrees fallback h s operand rd immediate mtime cs' :
  let after := csr_latch_stip_on_stce_disable scalar_menvcfg_addr mtime (hart_csr h) cs' in
  R_hart h s -> hart_priv h = PrivM ->
  scalar_menvcfg_fiom_stce_only (csr_menvcfg (hart_csr h)) ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_U) s true s tr) ->
  csr_write (hart_csr h) PrivM scalar_menvcfg_addr
    (scalar_menvcfg_operand h immediate operand) = Some cs' ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (scalar_menvcfg_sail_insn operand rd immediate))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite (ST.register_set scalar_menvcfg_reg (csr_menvcfg after) s) rd
      (scalar_csrrw_menvcfg_old h rd)) tr.
Proof.
  intros after Hrel Hpriv Hguard HU Hwrite.
  assert (Hmachine : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege h s Hrel), Hpriv. reflexivity. }
  assert (Hold : ST.register_lookup scalar_menvcfg_reg s = csr_menvcfg (hart_csr h))
    by exact (R_hart_menvcfg h s Hrel).
  assert (Hwb : scalar_menvcfg_sail_old s rd = scalar_csrrw_menvcfg_old h rd).
  { unfold scalar_menvcfg_sail_old, scalar_csrrw_menvcfg_old.
    rewrite ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero, Hold.
    assert (Hzero : Sail.zeros' 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
    now rewrite Hzero. }
  assert (Hsrc : scalar_menvcfg_operand h immediate operand =
    scalar_menvcfg_sail_src s immediate operand).
  { destruct immediate; [reflexivity | exact (R_hart_xregs _ _ Hrel operand)]. }
  assert (Hvalue : csr_menvcfg after =
    bv_and (scalar_menvcfg_sail_src s immediate operand) menvcfg_writable_mask).
  { rewrite <- Hsrc. unfold after, csr_latch_stip_on_stce_disable.
    destruct (_ && _); inversion Hwrite; reflexivity. }
  rewrite Hvalue, <- Hwb. apply sail_execute_machine_menvcfg_csrrw.
  - exact Hmachine.
  - now rewrite Hold.
  - exact HU.
Qed.

Theorem machine_menvcfg_csrrw_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic operand rd immediate cs' :
  let addr := scalar_menvcfg_addr in
  let src := scalar_menvcfg_operand h immediate operand in
  let old := scalar_csrrw_menvcfg_old h rd in
  let fetched := set_icache (set_tlb h tlb) ic in
  let after := csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs' in
  let written := write_xreg (set_csr fetched after) rd old in
  let next := bv_add_Z (hart_pc h) 4 in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  csr_write (hart_csr h) PrivM addr src = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw
    (Some (scalar_menvcfg_source_insn operand rd immediate)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to written next).
Proof.
  intros addr src old fetched after written next Hpriv Hwait Hnone Hwrite Hfetch.
  assert (Hcount : csr_mcountinhibit after = csr_mcountinhibit (hart_csr h)).
  { unfold after, csr_latch_stip_on_stce_disable. destruct (_ && _);
      inversion Hwrite; reflexivity. }
  assert (Hretire : retire_csr_to (hart_csr h) addr true written next = retire_to written next).
  { unfold retire_csr_to, retire_to, bump_counters, written.
    rewrite MisaPreservation.write_xreg_preserves_csr.
    cbn [set_csr hart_csr]. rewrite <- Hcount.
    unfold addr. reflexivity. }
  rewrite <- Hretire. unfold written, after.
  eapply StepUsing_CSR with (op := CsrRW)
    (ins := scalar_menvcfg_source_insn operand rd immediate)
    (rd := rd) (src_v := src) (do_write := true) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - destruct immediate; [right | left]; exists operand; repeat split.
  - unfold old, scalar_csrrw_menvcfg_old.
    destruct (bool_decide (bv_unsigned rd = 0)); [reflexivity |].
    rewrite Hpriv. apply scalar_read_menvcfg_machine.
  - now rewrite Hpriv.
Qed.
From RocqVMProofs.SailEquiv Require Import PCBridge MachineRegisterEquiv CsrEquiv_PlainRw
  ScalarAccessMenvcfgWriteBoundary ScalarAccessLoadState.

Local Lemma scalar_menvcfg_lookup_xreg_other r x :
  sail_xreg r = Some x ->
  ST.register_beq (ST.R_bitvector_64 x) scalar_menvcfg_reg = false.
Proof.
  intro Hx. apply register_bitvector_64_beq_false.
  pose proof (sail_xreg_ordinal_range r x Hx).
  cbn [scalar_menvcfg_reg ST.num_of_register_bitvector_64]; lia.
Qed.

Local Lemma scalar_menvcfg_set_hart_frame h s v cs' :
  R_hart h s ->
  csr_write (hart_csr h) PrivM scalar_menvcfg_addr v = Some cs' ->
  R_hart (set_csr h cs') (ST.register_set scalar_menvcfg_reg (csr_menvcfg cs') s).
Proof.
  intros Hrel Hwrite.
  destruct Hrel as [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  assert (Hx' : R_xregs (set_csr h cs') (ST.register_set scalar_menvcfg_reg (csr_menvcfg cs') s)).
  { intro r. specialize (Hx r).
    unfold sail_xread in *.
    destruct (sail_xreg r) as [x|] eqn:Hr; [|exact Hx].
    rewrite register_lookup_set_other by now apply scalar_menvcfg_lookup_xreg_other with (r := r).
    exact Hx. }
  inversion Hwrite; subst cs'; constructor.
  all: try solve [exact Hx'].
  all: try solve [unfold R_pc, sail_pc in *; rewrite register_lookup_set_other by reflexivity; exact Hpc].
  all: try solve [unfold R_privilege in *; rewrite register_lookup_set_other by reflexivity; exact Hpriv].
  all: try solve [destruct Hmc; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [destruct Hsc; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [destruct Hextra; constructor;
    first [rewrite register_lookup_set_same; reflexivity | rewrite register_lookup_set_other by reflexivity; assumption]].
  all: try solve [destruct Hcnt; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [unfold R_counter_inhibit in *; rewrite register_lookup_set_other by reflexivity; exact Hci].
  all: try solve [intro r; unfold sail_fread; rewrite register_lookup_set_other;
    [apply Hfr|apply register_bitvector_64_beq_false; pose proof (sail_freg_num_range r);
      cbn [scalar_menvcfg_reg ST.num_of_register_bitvector_64]; lia]].
  all: try solve [unfold R_fcsr in *; rewrite register_lookup_set_other by reflexivity; exact Hfcsr].
  all: try solve [destruct Hpmp as [Hcfg Haddr]; constructor; intro i;
    [unfold sail_pmpcfg_at | unfold sail_pmpaddr_at]; rewrite register_lookup_set_other by reflexivity;
    [exact (Hcfg i) | exact (Haddr i)]].
  all: try solve [unfold R_wait, sail_hart_state in *; rewrite register_lookup_set_other by reflexivity; exact Hwait].
  all: destruct Hb; constructor; try rewrite register_lookup_set_other by reflexivity; assumption.
Qed.

Theorem sail_execute_machine_menvcfg_csrrw_preserves_relation fallback h s
    operand rd immediate mtime cs' :
  let after := csr_latch_stip_on_stce_disable scalar_menvcfg_addr mtime (hart_csr h) cs' in
  let body := sail_xwrite (ST.register_set scalar_menvcfg_reg (csr_menvcfg after) s) rd
    (scalar_csrrw_menvcfg_old h rd) in
  R_hart h s -> hart_priv h = PrivM ->
  scalar_menvcfg_fiom_stce_only (csr_menvcfg (hart_csr h)) ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_U) s true s tr) ->
  csr_write (hart_csr h) PrivM scalar_menvcfg_addr
    (scalar_menvcfg_operand h immediate operand) = Some cs' ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.execute (scalar_menvcfg_sail_insn operand rd immediate))
    s Sail.RETIRE_SUCCESS body tr) /\
  R_hart (write_xreg (set_csr h after) rd (scalar_csrrw_menvcfg_old h rd)) body /\
  sail_nextpc body = sail_nextpc s.
Proof.
  intros after body Hrel Hpriv Hguard HU Hwrite. split.
  - exact (sail_execute_machine_menvcfg_csrrw_agrees fallback h s
      operand rd immediate mtime cs' Hrel Hpriv Hguard HU Hwrite).
  - unfold body. split.
    + apply R_hart_write_xreg.
      assert (Hvalue : csr_menvcfg after = csr_menvcfg cs').
      { unfold after, csr_latch_stip_on_stce_disable. destruct (_ && _); reflexivity. }
      rewrite Hvalue. unfold after. apply scalar_menvcfg_latch_preserves_hart_relation.
      now apply scalar_menvcfg_set_hart_frame with
        (v := scalar_menvcfg_operand h immediate operand).
    + rewrite xwrite_preserves_sail_nextpc. unfold sail_nextpc.
      now rewrite register_lookup_set_other by reflexivity.
Qed.
