(** * Machine CSRRW and CSRRWI on mepc and sepc *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge PCBridge
  ClockBridge FenceEquiv ScalarAccessLoadState CsrExecCore CsrComposition CsrEquiv_TrapCsrs
  CsrEquiv_SepcScause PrivEquiv_MretSret CsrEquiv_PlainRw CsrEquiv_DecodeMscratch MachineRegisterEquiv
  FloatEquiv_Freg SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  SatpModePreservation Sv39EquivPmpScan MisaPreservation ScalarAccessMscratchWriteback.

From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_epc_addr (supervisor : bool) : mword 12 :=
  if supervisor then plain_sepc_addr else trap_mepc_addr.

Definition scalar_epc_reg (supervisor : bool) : ST.register_bitvector_64 :=
  if supervisor then ST.sepc else ST.mepc.

Definition scalar_epc_get (cs : CsrState) (supervisor : bool) : word64 :=
  if supervisor then csr_sepc cs else csr_mepc cs.

Definition scalar_epc_lookup (s : ST.regstate) (supervisor : bool) : word64 :=
  ST.register_lookup (ST.R_bitvector_64 (scalar_epc_reg supervisor)) s.

Definition scalar_epc_set (s : ST.regstate) (supervisor : bool) (v : word64) : ST.regstate :=
  ST.register_set (ST.R_bitvector_64 (scalar_epc_reg supervisor)) v s.

Definition R_scalar_epc (cs : CsrState) (s : ST.regstate) (supervisor : bool) : Prop :=
  scalar_epc_lookup s supervisor = scalar_epc_get cs supervisor.

Definition scalar_epc_operand h immediate operand :=
  if immediate : bool then zext64 operand else read_xreg h operand.

Definition scalar_epc_source_insn supervisor operand rd immediate : Instr :=
  let addr := scalar_epc_addr supervisor in
  if immediate : bool then I_CSRImm CsrRW rd operand addr else I_CSRReg CsrRW rd operand addr.

Theorem scalar_source_epc_write_value cs cs' supervisor value :
  csr_write cs PrivM (scalar_epc_addr supervisor) value = Some cs' ->
  scalar_epc_get cs' supervisor = legalize_epc value.
Proof. destruct supervisor; intros Hwrite; inversion Hwrite; reflexivity. Qed.

Local Lemma scalar_epc_csr_frame cs cs' supervisor value :
  csr_write cs PrivM (scalar_epc_addr supervisor) value = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit cs /\
  csr_mip_sw cs' = csr_mip_sw cs /\ sstc_enabled cs' = sstc_enabled cs.
Proof. destruct supervisor; intros Hwrite; inversion Hwrite; repeat split. Qed.

Local Lemma scalar_read_epc_machine cfg cs irqs mtime supervisor :
  csr_read cfg cs PrivM irqs mtime (scalar_epc_addr supervisor) =
  Some (scalar_epc_get cs supervisor).
Proof. destruct supervisor; vm_compute; reflexivity. Qed.

Definition scalar_csrrw_epc_old h supervisor (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
  else scalar_epc_get (hart_csr h) supervisor.

Local Lemma scalar_epc_hart_lookup h s supervisor :
  R_hart h s -> R_scalar_epc (hart_csr h) s supervisor.
Proof.
  intros Hrel. unfold R_scalar_epc, scalar_epc_lookup.
  destruct supervisor; cbn [scalar_epc_reg scalar_epc_get].
  - exact (R_hart_sepc _ _ Hrel).
  - exact (R_mc_mepc _ _ (R_hart_machine_csrs _ _ Hrel)).
Qed.

Local Lemma scalar_epc_lookup_xreg_other supervisor r x :
  sail_xreg r = Some x ->
  ST.register_beq (ST.R_bitvector_64 x) (ST.R_bitvector_64 (scalar_epc_reg supervisor)) = false.
Proof.
  intro Hx. apply register_bitvector_64_beq_false.
  pose proof (sail_xreg_ordinal_range r x Hx).
  destruct supervisor; cbn [scalar_epc_reg ST.num_of_register_bitvector_64]; lia.
Qed.

Local Lemma scalar_epc_set_hart_frame h s supervisor v cs' :
  R_hart h s ->
  csr_write (hart_csr h) PrivM (scalar_epc_addr supervisor) v = Some cs' ->
  R_hart (set_csr h cs') (scalar_epc_set s supervisor (scalar_epc_get cs' supervisor)).
Proof.
  intros Hrel Hwrite.
  destruct Hrel as [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  assert (Hx' : R_xregs (set_csr h cs') (scalar_epc_set s supervisor (scalar_epc_get cs' supervisor))).
  { intro r. specialize (Hx r).
    unfold sail_xread, scalar_epc_set in *.
    destruct (sail_xreg r) as [x|] eqn:Hr; [|exact Hx].
    rewrite register_lookup_set_other by now apply scalar_epc_lookup_xreg_other with (r := r).
    exact Hx. }
  destruct supervisor; inversion Hwrite; subst cs'; constructor.
  all: unfold scalar_epc_set; cbn [scalar_epc_reg scalar_epc_get].
  all: try solve [exact Hx'].
  all: try solve [unfold R_pc, sail_pc in *; rewrite register_lookup_set_other by reflexivity; exact Hpc].
  all: try solve [unfold R_privilege in *; rewrite register_lookup_set_other by reflexivity; exact Hpriv].
  all: try solve [destruct Hmc; constructor;
    first [rewrite register_lookup_set_same; reflexivity | rewrite register_lookup_set_other by reflexivity; assumption]].
  all: try solve [destruct Hsc; constructor;
    first [rewrite register_lookup_set_same; reflexivity | rewrite register_lookup_set_other by reflexivity; assumption]].
  all: try solve [destruct Hextra; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [destruct Hcnt; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [unfold R_counter_inhibit in *; rewrite register_lookup_set_other by reflexivity; exact Hci].
  all: try solve [intro r; unfold sail_fread; rewrite register_lookup_set_other;
    [apply Hfr|apply register_bitvector_64_beq_false; pose proof (sail_freg_num_range r);
      cbn [ST.num_of_register_bitvector_64]; lia]].
  all: try solve [unfold R_fcsr in *; rewrite register_lookup_set_other by reflexivity; exact Hfcsr].
  all: try solve [destruct Hpmp as [Hcfg Haddr]; constructor; intro i;
    [unfold sail_pmpcfg_at | unfold sail_pmpaddr_at]; rewrite register_lookup_set_other by reflexivity;
    [exact (Hcfg i) | exact (Haddr i)]].
  all: try solve [unfold R_wait, sail_hart_state in *; rewrite register_lookup_set_other by reflexivity; exact Hwait].
  all: destruct Hb; constructor; try rewrite register_lookup_set_other by reflexivity; assumption.
Qed.

Theorem scalar_csrrw_epc_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic supervisor operand rd (immediate : bool) cs' :
  let addr := scalar_epc_addr supervisor in
  let h_read := set_icache (set_tlb h tlb) ic in
  let src := scalar_epc_operand h immediate operand in
  let source_insn := scalar_epc_source_insn supervisor operand rd immediate in
  let old := scalar_csrrw_epc_old h supervisor rd in
  let h_write := write_xreg (set_csr h_read cs') rd old in
  let next := bv_add_Z (hart_pc h) 4 in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  csr_write (hart_csr h) PrivM addr src = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to h_write next).
Proof.
  intros addr h_read src source_insn old h_write next Hpriv Hwait Hnone Hwrite Hfetch.
  assert (Hretire : retire_csr_to (hart_csr h) addr true h_write next = retire_to h_write next).
  { pose proof (proj1 (scalar_epc_csr_frame _ _ _ _ Hwrite)) as Hcount.
    unfold retire_csr_to, retire_to, bump_counters, h_write.
    rewrite MisaPreservation.write_xreg_preserves_csr.
    cbn [set_csr hart_csr]. rewrite <- Hcount.
    unfold addr. destruct supervisor; reflexivity. }
  assert (Hlatch : csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs' = cs').
  { unfold addr. destruct supervisor; reflexivity. }
  rewrite <- Hretire. unfold h_write. rewrite <- Hlatch.
  eapply StepUsing_CSR with (op := CsrRW) (ins := source_insn)
    (rd := rd) (src_v := src) (do_write := true) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - destruct immediate; [right | left]; exists operand; repeat split.
  - unfold old, scalar_csrrw_epc_old.
    destruct (bool_decide (bv_unsigned rd = 0)); [reflexivity|].
    rewrite Hpriv. apply scalar_read_epc_machine.
  - now rewrite Hpriv.
Qed.


Local Lemma scalar_mepc_addr_not_mip :
  @eq_vec 12 trap_mepc_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Local Lemma scalar_mepc_addr_not_sip :
  @eq_vec 12 trap_mepc_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Local Lemma scalar_mepc_csr_check_runs fallback s access :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result trap_mepc_addr ST.Machine access)
      s (ST.CSR_Check_OK tt) s tr.
Proof.
  apply check_CSR_result_trap_always_ok_runs.
  destruct access; [apply check_CSR_mepc_machine_read | apply check_CSR_mepc_machine_write |
                    apply check_CSR_mepc_machine_rw].
Qed.

Theorem scalar_doCSR_epc_csrrw_runs fallback s supervisor rd src src_zero :
  let old := scalar_epc_lookup s supervisor in
  let rd_zero := Instances.generic_eq (ST.Regidx rd) Sail.zreg in
  let wb := if rd_zero then Sail.zeros' 64 else old in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  epc_aligned (ST.register_lookup SailPostlude.sail_misa_reg s) old ->
  (supervisor = true -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_epc_addr supervisor) src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW rd_zero src_zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite (scalar_epc_set s supervisor (legalize_epc src)) rd wb) tr.
Proof.
  cbn zeta. intros Hpriv Halign HS.
  destruct supervisor.
  - destruct (doCSR_csrrw_sepc_machine fallback s rd src src_zero Hpriv Halign (HS eq_refl)) as [tr Hrun].
    exists tr. destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg); exact Hrun.
  - assert (Hw : forall v, exists f tr,
      sail_run (with_registers fallback) (Sail.write_CSR trap_mepc_addr v) s
      (@Values.Ok word64 unit f) (ST.register_set trap_mepc_reg (legalize_epc v) s) tr).
    { intro v. destruct (sail_write_mepc_exact fallback s v) as [tr Hrun].
      exists (legalize_epc v), tr. exact Hrun. }
    destruct (doCSR_trap_csrrw_machine trap_mepc_addr ST.mepc (fun _ v => legalize_epc v)
      fallback s rd src src_zero (scalar_epc_lookup s false) Hpriv
      scalar_mepc_addr_not_mip scalar_mepc_addr_not_sip (scalar_mepc_csr_check_runs fallback s)
      (sail_read_mepc_exact fallback s Halign) Hw) as [tr Hrun].
    exists tr. destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg); exact Hrun.
Qed.

Theorem scalar_sail_epc_csrrw_body board mem h s supervisor (operand rd : reg_id) (immediate : bool) cs' :
  let addr := scalar_epc_addr supervisor in
  let old := scalar_csrrw_epc_old h supervisor rd in
  let changed := scalar_epc_set s supervisor (scalar_epc_get cs' supervisor) in
  let body := sail_xwrite changed rd old in
  let instruction := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate ST.CSRRW in
  let value := scalar_epc_operand h immediate operand in
  R_hart h s -> hart_priv h = PrivM ->
  epc_aligned (csr_misa (hart_csr h)) (scalar_epc_get (hart_csr h) supervisor) ->
  (supervisor = true -> exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  csr_write (hart_csr h) PrivM addr value = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd old) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros addr old changed body instruction value Hrel Hmachine Halign HS Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  pose proof (scalar_epc_hart_lookup h s supervisor Hrel) as Hold.
  unfold R_scalar_epc in Hold.
  assert (Halign_sail : epc_aligned (ST.register_lookup SailPostlude.sail_misa_reg s)
    (scalar_epc_lookup s supervisor)).
  { rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hrel)), Hold. exact Halign. }
  set (src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  set (src_zero := if immediate then @eq_vec 5 operand (Sail.zeros' 5)
    else Instances.generic_eq (ST.Regidx operand) Sail.zreg).
  assert (Hvalue : scalar_epc_get cs' supervisor = legalize_epc src).
  { rewrite (scalar_source_epc_write_value _ _ _ _ Hwrite).
    destruct immediate; [reflexivity | apply f_equal; exact (R_hart_xregs _ _ Hrel operand)]. }
  destruct (scalar_doCSR_epc_csrrw_runs reject_effects s supervisor rd src src_zero Hpriv Halign_sail HS)
    as (tdo & Hdo).
  assert (Hbody : sail_xwrite (scalar_epc_set s supervisor (legalize_epc src)) rd
    (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
     else scalar_epc_lookup s supervisor) = body).
  { unfold body, changed, old, scalar_csrrw_epc_old.
    assert (Hrd : Instances.generic_eq (ST.Regidx rd) Sail.zreg = bool_decide (bv_unsigned rd = 0))
      by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero rd).
    rewrite Hrd, <- Hvalue, Hold.
    assert (Hzero : Sail.zeros' 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
    now rewrite Hzero. }
  change (sail_run (with_registers reject_effects)
    (Sail.doCSR addr src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) src_zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite (scalar_epc_set s supervisor (legalize_epc src)) rd
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
       else scalar_epc_lookup s supervisor)) tdo) in Hdo.
  rewrite Hbody in Hdo.
  assert (Hrun : exists tr, sail_run (with_registers reject_effects) (Sail.execute instruction)
    s Sail.RETIRE_SUCCESS body tr).
  { destruct immediate.
    - exact (execute_csr_imm_from_doCSR reject_effects s addr operand rd ST.CSRRW body tdo Hdo).
    - exact (execute_csr_reg_from_doCSR reject_effects s addr operand rd ST.CSRRW body tdo Hdo). }
  destruct Hrun as [tr Hrun].
  split.
  - exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - unfold body, changed. split.
    + apply R_hart_write_xreg. now apply scalar_epc_set_hart_frame with (v := value).
    + rewrite xwrite_preserves_sail_nextpc. unfold sail_nextpc, scalar_epc_set.
      rewrite register_lookup_set_other by (destruct supervisor; reflexivity). reflexivity.
Qed.
