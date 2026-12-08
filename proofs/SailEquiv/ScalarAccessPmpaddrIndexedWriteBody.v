(** * Paired hart instruction bodies for machine PMP address CSRRW/I *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  XRegBridge PCBridge ClockBridge FenceEquiv MachineRegisterEquiv CsrExecCore MisaPreservation
  CsrEquiv_PlainRw CsrEquiv_DecodeMscratch CsrComposition ScalarAccessLoadState
  ScalarAccessCsrDecodeComplete ScalarAccessCsrDecodeSymbolicComplete
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  ScalarAccessMscratchWriteback ScalarAccessMachineStatusWriteHart
  PmpEquivTor ScalarAccessPmpaddrWriteExact ScalarAccessPmpaddrWriteRelation ScalarAccessPmpaddrWriteProjection ScalarAccessPmpaddrIndexedCsr CsrEquiv_TrapCsrs
  CsrEquiv_SupervisorVecSatp.
From RocqVMProofs.SailEquiv Require SailPostlude CsrBodyMcountinhibit.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.



Definition scalar_pmpaddr_indexed_csrrw_source_insn index operand rd (immediate : bool) : Instr :=
  if immediate then I_CSRImm CsrRW rd operand (scalar_pmpaddr_indexed_csr index)
  else I_CSRReg CsrRW rd operand (scalar_pmpaddr_indexed_csr index).

Definition scalar_pmpaddr_indexed_csrrw_word index operand rd immediate :=
  encode_csr_raw (scalar_pmpaddr_indexed_csr index) operand rd immediate ST.CSRRW.

Definition scalar_pmpaddr_indexed_csrrw_sail_insn index operand rd immediate :=
  sail_csr_decoded (scalar_pmpaddr_indexed_csr index) operand rd immediate ST.CSRRW.

Theorem scalar_pmpaddr_indexed_csrrw_decode_iff index word operand rd immediate :
  decode32 word = Some (scalar_pmpaddr_indexed_csrrw_source_insn index operand rd immediate) <->
  word = scalar_pmpaddr_indexed_csrrw_word index operand rd immediate.
Proof.
  destruct immediate.
  - change (decode32 word = Some (I_CSRImm CsrRW rd operand (scalar_pmpaddr_indexed_csr index)) <->
      word = encode_csr_imm (scalar_pmpaddr_indexed_csr index) operand rd ST.CSRRW).
    split; [apply (scalar_decoded_csrimm_is_encoded word (scalar_pmpaddr_indexed_csr index) operand rd ST.CSRRW) |
      intros ->; apply (vm_decode_csr_imm (scalar_pmpaddr_indexed_csr index) operand rd ST.CSRRW)].
  - change (decode32 word = Some (I_CSRReg CsrRW rd operand (scalar_pmpaddr_indexed_csr index)) <->
      word = encode_csr_reg (scalar_pmpaddr_indexed_csr index) operand rd ST.CSRRW).
    split; [apply (scalar_decoded_csrreg_is_encoded word (scalar_pmpaddr_indexed_csr index) operand rd ST.CSRRW) |
      intros ->; apply (vm_decode_csr_reg (scalar_pmpaddr_indexed_csr index) operand rd ST.CSRRW)].
Qed.

Theorem sail_decode_pmpaddr_indexed_csrrw_exact index operand rd immediate :
  Sail.ext_decode (scalar_pmpaddr_indexed_csrrw_word index operand rd immediate) =
    ST.returnM (scalar_pmpaddr_indexed_csrrw_sail_insn index operand rd immediate).
Proof. apply scalar_sail_decode_csr_symbolic. Qed.

Definition scalar_pmpaddr_indexed_csrrw_old index (Hindex : (index < 16)%nat) h (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
  else pmp_addr (csr_pmp (hart_csr h)) (Fin.of_nat_lt Hindex).

Lemma scalar_pmpaddr_indexed_csr_write_frame cs cs' index value :
  (index < 16)%nat ->
  csr_write cs PrivM (scalar_pmpaddr_indexed_csr index) value = Some cs' ->
  csr_pmp cs' = write_pmpaddr_idx (csr_pmp cs) index value /\
  csr_mcountinhibit cs' = csr_mcountinhibit cs /\
  csr_mip_sw cs' = csr_mip_sw cs /\ sstc_enabled cs' = sstc_enabled cs.
Proof.
  intros Hindex Hwrite.
  do 16 (destruct index as [|index]; [inversion Hwrite; repeat split|]).
  lia.
Qed.

Theorem scalar_pmpaddr_indexed_set_hart_frame h s v cs' index (Hindex : (index < 16)%nat) :
  R_hart h s ->
  (index = 15%nat -> Sail.pmpTORLocked (sail_pmpcfg s 16) = false) ->
  csr_write (hart_csr h) PrivM (scalar_pmpaddr_indexed_csr index) v = Some cs' ->
  R_hart (set_csr h cs') (scalar_sail_pmpaddr_write_state s (Z.of_nat index) v).
Proof.
  intros Hrel Htail Hwrite.
  pose proof (proj1 (scalar_pmpaddr_indexed_csr_write_frame _ _ _ _ Hindex Hwrite)) as Hsource.
  assert (Hpmp' : R_pmp cs' (scalar_sail_pmpaddr_write_state s (Z.of_nat index) v)).
  { apply (scalar_pmpaddr_write_preserves_pmp_relation (hart_csr h) cs' s index v);
      [lia | exact (R_hart_pmp _ _ Hrel) | exact Hsource | exact Htail]. }
  set (cs := hart_csr h) in *.
  assert (Hcs' : cs' = mkCsrState
    (csr_misa cs)
    (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
    (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
    (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
    (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
    (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs)
    (csr_mcycle cs) (csr_minstret cs) (write_pmpaddr_idx (csr_pmp cs) index v)).
  { do 16 (destruct index as [|index]; [inversion Hwrite; reflexivity|]). lia. }
  destruct Hrel as [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  assert (Hx' : R_xregs (set_csr h cs') (scalar_sail_pmpaddr_write_state s (Z.of_nat index) v)).
  { intro r. specialize (Hx r).
    unfold sail_xread in *.
    destruct (sail_xreg r) as [x|] eqn:Hr; [|exact Hx].
    rewrite scalar_sail_pmpaddr_write_lookup_other by reflexivity. exact Hx. }
  rewrite Hcs' in Hx', Hpmp' |- *. constructor.
  all: try solve [exact Hx'].
  all: try solve [exact Hpmp'].
  all: try solve [unfold R_pc, sail_pc in *;
    rewrite scalar_sail_pmpaddr_write_lookup_other by reflexivity; exact Hpc].
  all: try solve [unfold R_privilege in *;
    rewrite scalar_sail_pmpaddr_write_lookup_other by reflexivity; exact Hpriv].
  all: try solve [destruct Hmc; constructor; rewrite scalar_sail_pmpaddr_write_lookup_other by reflexivity; assumption].
  all: try solve [destruct Hsc; constructor; rewrite scalar_sail_pmpaddr_write_lookup_other by reflexivity; assumption].
  all: try solve [destruct Hextra; constructor; rewrite scalar_sail_pmpaddr_write_lookup_other by reflexivity; assumption].
  all: try solve [destruct Hcnt; constructor; rewrite scalar_sail_pmpaddr_write_lookup_other by reflexivity; assumption].
  all: try solve [unfold R_counter_inhibit in *;
    rewrite scalar_sail_pmpaddr_write_lookup_other by reflexivity; exact Hci].
  all: try solve [intro r; unfold sail_fread; rewrite scalar_sail_pmpaddr_write_lookup_other by reflexivity; apply Hfr].
  all: try solve [unfold R_fcsr in *; rewrite scalar_sail_pmpaddr_write_lookup_other by reflexivity; exact Hfcsr].
  all: try solve [unfold R_wait, sail_hart_state in *;
    rewrite scalar_sail_pmpaddr_write_lookup_other by reflexivity; exact Hwait].
  all: destruct Hb; constructor; try rewrite scalar_sail_pmpaddr_write_lookup_other by reflexivity; assumption.
Qed.


Theorem scalar_pmpaddr_indexed_csrrw_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic index (Hindex : (index < 16)%nat) operand rd (immediate : bool) cs' :
  let addr := (scalar_pmpaddr_indexed_csr index) in
  let h_read := set_icache (set_tlb h tlb) ic in
  let src := scalar_status_operand h immediate operand in
  let source_insn := scalar_pmpaddr_indexed_csrrw_source_insn index operand rd immediate in
  let old := scalar_pmpaddr_indexed_csrrw_old index Hindex h rd in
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
  { unfold addr. do 16 (destruct index as [|index]; [reflexivity|]). lia. }
  unfold h_write. rewrite <- Hlatch.
  eapply StepUsing_CSR with (op := CsrRW) (ins := source_insn)
    (rd := rd) (src_v := src) (do_write := true) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - destruct immediate; [right | left]; exists operand; repeat split.
  - unfold old, scalar_pmpaddr_indexed_csrrw_old.
    destruct (bool_decide (bv_unsigned rd = 0)); [reflexivity|].
    rewrite Hpriv. apply scalar_pmpaddr_indexed_source_read.
  - now rewrite Hpriv.
Qed.



Theorem scalar_doCSR_pmpaddr_indexed_csrrw_runs fallback s index rd src (zero : bool) :
  let old := if Instances.generic_eq (ST.Regidx rd) Sail.zreg
    then Sail.zeros' 64 else sail_pmpaddr s (Z.of_nat index) in
  (index < 16)%nat ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_pmpaddr_indexed_csr index) src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite (scalar_sail_pmpaddr_write_state s (Z.of_nat index) src) rd old) tr.
Proof.
  intros old Hindex Hpriv.
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as (tp & Hp).
  destruct (sail_pmpaddr_indexed_csr_read_exact fallback s index Hindex) as (tr & Hr).
  destruct (sail_pmpaddr_indexed_csr_write_exact fallback s index src Hindex) as (tw & Hw).
  destruct (sail_wX_bits_runs fallback (scalar_sail_pmpaddr_write_state s (Z.of_nat index) src) rd old) as (tx & Hx).
  assert (Hcheck : forall access,
    Sail.check_CSR_result (scalar_pmpaddr_indexed_csr index) ST.Machine access =
      ST.returnM (ST.CSR_Check_OK tt)) by (intro access; now apply sail_pmpaddr_indexed_csr_machine_check).
  assert (H344 : @eq_vec 12 (scalar_pmpaddr_indexed_csr index)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false)
    by (do 16 (destruct index as [|index]; [reflexivity|]); lia).
  assert (H144 : @eq_vec 12 (scalar_pmpaddr_indexed_csr index)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false)
    by (do 16 (destruct index as [|index]; [reflexivity|]); lia).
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


Theorem scalar_sail_pmpaddr_indexed_csrrw_hart_body board mem h s
    index (Hindex : (index < 16)%nat) (operand rd : reg_id) (immediate : bool) cs' :
  let addr := (scalar_pmpaddr_indexed_csr index) in
  let value := scalar_status_operand h immediate operand in
  let old := scalar_pmpaddr_indexed_csrrw_old index Hindex h rd in
  let insn := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate ST.CSRRW in
  let body := sail_xwrite (scalar_sail_pmpaddr_write_state s (Z.of_nat index) value) rd old in
  R_hart h s -> hart_priv h = PrivM ->
  (index = 15%nat -> Sail.pmpTORLocked (sail_pmpcfg s 16) = false) ->
  csr_write (hart_csr h) PrivM addr value = Some cs' ->
  (exists tr, sail_run (sail_scalar_physical_effects board) (Sail.execute insn)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) tr) /\
  R_hart (write_xreg (set_csr h cs') rd old) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros addr value old insn body Hrel Hmachine Htail Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  assert (Hold : sail_pmpaddr s (Z.of_nat index) = pmp_addr (csr_pmp (hart_csr h)) (Fin.of_nat_lt Hindex)).
  { symmetry. apply (scalar_pmpaddr_at_of_nat _ _ index Hindex). exact (R_hart_pmp _ _ Hrel). }
  set (raw_src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  assert (Hsrc : raw_src = value).
  { destruct immediate; [reflexivity | symmetry; exact (R_hart_xregs _ _ Hrel operand)]. }
  assert (Hrd : Instances.generic_eq (ST.Regidx rd) Sail.zreg = bool_decide (bv_unsigned rd = 0))
    by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero rd).
  assert (Hzero : Sail.zeros' 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
  assert (Hrun : exists tr, sail_run (with_registers reject_effects) (Sail.execute insn)
    s Sail.RETIRE_SUCCESS body tr).
  { set (zero := bool_decide (bv_unsigned operand = 0)).
    destruct (scalar_doCSR_pmpaddr_indexed_csrrw_runs reject_effects s index rd raw_src zero Hindex Hpriv)
      as (tdo & Hdo).
    change (sail_run (with_registers reject_effects)
      (Sail.doCSR addr raw_src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
      s Sail.RETIRE_SUCCESS (sail_xwrite (scalar_sail_pmpaddr_write_state s (Z.of_nat index) raw_src) rd
        (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
          else sail_pmpaddr s (Z.of_nat index))) tdo) in Hdo.
    assert (Hbody : sail_xwrite (scalar_sail_pmpaddr_write_state s (Z.of_nat index) raw_src) rd
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
        else sail_pmpaddr s (Z.of_nat index)) = body).
    { unfold body, old, scalar_pmpaddr_indexed_csrrw_old. now rewrite Hsrc, Hrd, Hzero, Hold. }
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
    + apply R_hart_write_xreg. exact (scalar_pmpaddr_indexed_set_hart_frame h s value cs' index Hindex Hrel Htail Hwrite).
    + rewrite xwrite_preserves_sail_nextpc.
      unfold sail_nextpc, scalar_sail_pmpaddr_write_state.
      now rewrite register_lookup_set_other by reflexivity.
Qed.

