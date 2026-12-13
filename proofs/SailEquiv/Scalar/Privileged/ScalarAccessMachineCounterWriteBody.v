(** * Paired hart instruction bodies for machine mcycle and minstret CSRRW/I *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  XRegBridge PCBridge ClockBridge FenceEquiv MachineRegisterEquiv CsrExecCore
  CsrEquiv_PlainRw CsrEquiv_DecodeMscratch ScalarAccessLoadState
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  ScalarAccessMscratchWriteback ScalarAccessMachineStatusWriteHart
  CounterCsrWrite ScalarAccessMachineCounterRead CsrEquiv_TrapCsrs
  CsrEquiv_SupervisorVecSatp.
From RocqVMProofs.SailEquiv Require SailPostlude CsrBodyMcountinhibit.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.


Definition scalar_machine_counter_csrrw_source_insn instret operand rd (immediate : bool) : Instr :=
  if immediate then I_CSRImm CsrRW rd operand (scalar_machine_counter_addr instret)
  else I_CSRReg CsrRW rd operand (scalar_machine_counter_addr instret).

Definition scalar_machine_counter_csrrw_old h instret (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
  else scalar_machine_counter_value instret (hart_csr h).

Definition scalar_machine_counter_write_state (instret : bool) s (v : word64) :=
  if instret then write_minstret_state s v else ST.register_set sail_mcycle_reg v s.

Theorem sail_write_machine_counter_exact fallback s instret (v : word64) :
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR (scalar_machine_counter_addr instret) v)
    s (@Values.Ok word64 unit v) (scalar_machine_counter_write_state instret s v) tr.
Proof.
  destruct instret.
  - apply sail_write_minstret_exact.
  - change (exists tr, sail_run (with_registers fallback)
      (ST.Defs.bind (ST.Defs.read_reg sail_mcycle_reg) (fun old =>
        ST.Defs.bind (ST.Defs.write_reg sail_mcycle_reg
          (@update_subrange_vec_dec 64 old 63 0 v)) (fun _ =>
          ST.returnM (@Values.Ok word64 unit v))))
      s (@Values.Ok word64 unit v) (ST.register_set sail_mcycle_reg v s) tr).
    eexists. econstructor; [reflexivity |].
    cbn beta. rewrite CounterCsrWrite.update_full_counter.
    econstructor; [reflexivity | constructor].
Qed.

Lemma scalar_machine_counter_write_source_frame instret cs v cs' :
  csr_write cs PrivM (scalar_machine_counter_addr instret) v = Some cs' ->
  scalar_machine_counter_value instret cs' = v /\
  csr_mcountinhibit cs' = csr_mcountinhibit cs /\
  csr_mip_sw cs' = csr_mip_sw cs /\
  sstc_enabled cs' = sstc_enabled cs.
Proof. destruct instret; intro Hwrite; inversion Hwrite; repeat split. Qed.

Local Ltac solve_counter_frame_lookup :=
  repeat rewrite register_lookup_set_other by reflexivity.

Local Lemma scalar_machine_counter_frame_xreg rd x :
  sail_xreg rd = Some x ->
  ST.register_beq (ST.R_bitvector_64 x) sail_mcycle_reg = false /\
  ST.register_beq (ST.R_bitvector_64 x) sail_minstret_reg = false.
Proof.
  intro Hx. pose proof (sail_xreg_ordinal_range rd x Hx).
  split; apply register_bitvector_64_beq_false;
    cbn [sail_mcycle_reg sail_minstret_reg ST.num_of_register_bitvector_64]; lia.
Qed.

Local Lemma scalar_machine_counter_set_hart_frame h s instret v cs' :
  R_hart h s ->
  csr_write (hart_csr h) PrivM (scalar_machine_counter_addr instret) v = Some cs' ->
  R_hart (set_csr h cs') (scalar_machine_counter_write_state instret s v).
Proof.
  intros Hrel Hwrite.
  destruct Hrel as [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  assert (Hx' : R_xregs (set_csr h cs') (scalar_machine_counter_write_state instret s v)).
  { intro r. specialize (Hx r).
    unfold sail_xread in *.
    destruct (sail_xreg r) as [x|] eqn:Hr; [|exact Hx].
    destruct (scalar_machine_counter_frame_xreg _ _ Hr) as [Hcy Hir].
    unfold scalar_machine_counter_write_state; destruct instret; unfold write_minstret_state.
    all: solve_counter_frame_lookup; rewrite register_lookup_set_other by assumption; exact Hx. }
  destruct instret; inversion Hwrite; subst cs';
    unfold scalar_machine_counter_write_state, write_minstret_state; constructor.
  all: try solve [exact Hx'].
  all: try solve [unfold R_pc, sail_pc in *; solve_counter_frame_lookup; exact Hpc].
  all: try solve [unfold R_privilege in *; solve_counter_frame_lookup; exact Hpriv].
  all: try solve [destruct Hmc; constructor; solve_counter_frame_lookup; assumption].
  all: try solve [destruct Hsc; constructor; solve_counter_frame_lookup; assumption].
  all: try solve [destruct Hextra; constructor; solve_counter_frame_lookup; assumption].
  all: try solve [destruct Hcnt; constructor; solve_counter_frame_lookup;
    first [rewrite register_lookup_set_same; reflexivity | assumption]].
  all: try solve [unfold R_counter_inhibit in *; solve_counter_frame_lookup; exact Hci].
  all: try solve [intro r; unfold sail_fread; solve_counter_frame_lookup;
    rewrite register_lookup_set_other;
    [apply Hfr|apply register_bitvector_64_beq_false; pose proof (sail_freg_num_range r);
      cbn [sail_mcycle_reg sail_minstret_reg ST.num_of_register_bitvector_64]; lia]].
  all: try solve [unfold R_fcsr in *; solve_counter_frame_lookup; exact Hfcsr].
  all: try solve [destruct Hpmp as [Hcfg Haddr]; constructor; intro i;
    [unfold sail_pmpcfg_at | unfold sail_pmpaddr_at]; solve_counter_frame_lookup;
    [exact (Hcfg i) | exact (Haddr i)]].
  all: try solve [unfold R_wait, sail_hart_state in *; solve_counter_frame_lookup; exact Hwait].
  all: destruct Hb; constructor; solve_counter_frame_lookup; assumption.
Qed.

Theorem scalar_machine_counter_csrrw_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic instret operand rd (immediate : bool) cs' :
  let addr := (scalar_machine_counter_addr instret) in
  let h_read := set_icache (set_tlb h tlb) ic in
  let src := scalar_status_operand h immediate operand in
  let source_insn := scalar_machine_counter_csrrw_source_insn instret operand rd immediate in
  let old := scalar_machine_counter_csrrw_old h instret rd in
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
  { destruct instret; reflexivity. }
  unfold h_write. rewrite <- Hlatch.
  eapply StepUsing_CSR with (op := CsrRW) (ins := source_insn)
    (rd := rd) (src_v := src) (do_write := true) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - destruct immediate; [right | left]; exists operand; repeat split.
  - unfold old, scalar_machine_counter_csrrw_old.
    destruct (bool_decide (bv_unsigned rd = 0)); [reflexivity|].
    rewrite Hpriv. destruct instret; reflexivity.
  - now rewrite Hpriv.
Qed.



Theorem scalar_doCSR_machine_counter_csrrw_runs fallback s instret rd src (zero : bool) :
  let old := if Instances.generic_eq (ST.Regidx rd) Sail.zreg
    then Sail.zeros' 64 else scalar_machine_counter_lookup instret s in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_machine_counter_addr instret) src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite (scalar_machine_counter_write_state instret s src) rd old) tr.
Proof.
  intros old Hpriv.
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as (tp & Hp).
  destruct (sail_read_machine_counter_exact fallback s instret) as (tr & Hr).
  destruct (sail_write_machine_counter_exact fallback s instret src) as (tw & Hw).
  destruct (sail_wX_bits_runs fallback (scalar_machine_counter_write_state instret s src) rd old) as (tx & Hx).
  assert (Hcheck : forall access,
    Sail.check_CSR_result (scalar_machine_counter_addr instret) ST.Machine access =
      ST.returnM (ST.CSR_Check_OK tt)) by (destruct instret, access; vm_compute; reflexivity).
  assert (H344 : @eq_vec 12 (scalar_machine_counter_addr instret)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false)
    by (destruct instret; reflexivity).
  assert (H144 : @eq_vec 12 (scalar_machine_counter_addr instret)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false)
    by (destruct instret; reflexivity).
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


Theorem scalar_sail_machine_counter_csrrw_hart_body board mem h s instret
    (operand rd : reg_id) (immediate : bool) cs' :
  let addr := (scalar_machine_counter_addr instret) in
  let value := scalar_status_operand h immediate operand in
  let old := scalar_machine_counter_csrrw_old h instret rd in
  let insn := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate ST.CSRRW in
  let body := sail_xwrite (scalar_machine_counter_write_state instret s value) rd old in
  R_hart h s -> hart_priv h = PrivM ->
  csr_write (hart_csr h) PrivM addr value = Some cs' ->
  (exists tr, sail_run (sail_scalar_physical_effects board) (Sail.execute insn)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) tr) /\
  R_hart (write_xreg (set_csr h cs') rd old) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros addr value old insn body Hrel Hmachine Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  assert (Hold : scalar_machine_counter_lookup instret s = scalar_machine_counter_value instret (hart_csr h)).
  { apply scalar_machine_counter_related. exact (R_hart_counters _ _ Hrel). }
  set (raw_src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  assert (Hsrc : raw_src = value).
  { destruct immediate; [reflexivity | symmetry; exact (R_hart_xregs _ _ Hrel operand)]. }
  assert (Hrd : Instances.generic_eq (ST.Regidx rd) Sail.zreg = bool_decide (bv_unsigned rd = 0))
    by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero rd).
  assert (Hzero : Sail.zeros' 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
  assert (Hrun : exists tr, sail_run (with_registers reject_effects) (Sail.execute insn)
    s Sail.RETIRE_SUCCESS body tr).
  { set (zero := bool_decide (bv_unsigned operand = 0)).
    destruct (scalar_doCSR_machine_counter_csrrw_runs reject_effects s instret rd raw_src zero Hpriv)
      as (tdo & Hdo).
    change (sail_run (with_registers reject_effects)
      (Sail.doCSR addr raw_src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
      s Sail.RETIRE_SUCCESS (sail_xwrite (scalar_machine_counter_write_state instret s raw_src) rd
        (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
          else scalar_machine_counter_lookup instret s)) tdo) in Hdo.
    assert (Hbody : sail_xwrite (scalar_machine_counter_write_state instret s raw_src) rd
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
        else scalar_machine_counter_lookup instret s) = body).
    { unfold body, old, scalar_machine_counter_csrrw_old. now rewrite Hsrc, Hrd, Hzero, Hold. }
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
    + apply R_hart_write_xreg. exact (scalar_machine_counter_set_hart_frame h s instret value cs' Hrel Hwrite).
    + rewrite xwrite_preserves_sail_nextpc. unfold sail_nextpc, scalar_machine_counter_write_state.
      destruct instret; unfold write_minstret_state;
        repeat rewrite register_lookup_set_other by reflexivity; reflexivity.
Qed.

Theorem scalar_machine_counter_write_latch instret s rd (v old : word64) :
  ST.register_lookup sail_minstret_increment_reg
    (sail_xwrite (scalar_machine_counter_write_state instret s v) rd old) =
  if instret then false else ST.register_lookup sail_minstret_increment_reg s.
Proof.
  rewrite (sail_xwrite_lookup_other_bucket _ rd old sail_minstret_increment_reg) by
    (intros; discriminate).
  unfold scalar_machine_counter_write_state.
  destruct instret; unfold write_minstret_state.
  - apply register_lookup_set_same.
  - apply register_lookup_set_other. reflexivity.
Qed.

Theorem scalar_machine_counter_write_clock_gate instret s rd (v old : word64) :
  let body := sail_xwrite (scalar_machine_counter_write_state instret s v) rd old in
  clock_gate body (ST.register_lookup sail_priv_reg body) =
  clock_gate s (ST.register_lookup sail_priv_reg s).
Proof.
  intros body. unfold body, clock_gate. fold sail_mcountinhibit_reg.
  rewrite (sail_xwrite_lookup_other_number _ rd old ST.mcyclecfg) by
    (cbn [ST.num_of_register_bitvector_64]; lia).
  rewrite (sail_xwrite_lookup_other_bucket _ rd old sail_priv_reg) by (intros; discriminate).
  rewrite (sail_xwrite_lookup_other_bucket _ rd old sail_mcountinhibit_reg) by (intros; discriminate).
  unfold scalar_machine_counter_write_state.
  destruct instret; unfold write_minstret_state; solve_counter_frame_lookup; reflexivity.
Qed.

