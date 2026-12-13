(** * Trap-vector legalization for the configured RV64 board. *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge PCBridge
  ClockBridge FenceEquiv ScalarAccessLoadState CsrExecCore CsrComposition CsrEquiv_TrapCsrs
  CsrEquiv_SupervisorVecSatp PrivEquiv_MretSret CsrEquiv_PlainRw CsrEquiv_DecodeMscratch MachineRegisterEquiv
  FloatEquiv_Freg SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  SatpModePreservation Sv39EquivPmpScan MisaPreservation ScalarAccessMscratchWriteback
  IrqEquivSelect IrqEquivMtiComposition BoardTrapVectorModes TrapEquivProjection.

Import ListNotations.
Open Scope Z_scope.

Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Local Lemma tvec_mode_slice (v : word64) :
  Sail._get_Mtvec_Mode v = bv_extract 0 2 v.
Proof.
  unfold Sail._get_Mtvec_Mode, subrange_vec_dec.
  rewrite autocast_refl. unfold to_word_idx.
  rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Local Lemma tvec_mode_update (v : word64) (mode : mword 2) :
  Sail._update_Mtvec_Mode v mode = bv_set_field v 0%N mode.
Proof.
  unfold Sail._update_Mtvec_Mode, update_subrange_vec_dec.
  rewrite autocast_refl. unfold to_word_idx.
  rewrite MachineWord.cast_idx_refl.
  apply (update_slice_eq_bv_set_field v 0%N 2%N mode). lia.
Qed.

Local Lemma tvec_mask (j : N) :
  bv_bit (Z_to_bv 64 3) j = (j <? 2)%N.
Proof.
  unfold bv_bit. change (Z.testbit 3 (Z.of_N j) = (j <? 2)%N).
  change 3 with (Z.ones 2).
  destruct (N.ltb_spec j 2).
  - apply Z.ones_spec_low. lia.
  - apply Z.ones_spec_high. lia.
Qed.

Local Lemma tvec_update_is_masked (v old : word64) :
  bv_set_field v 0%N (bv_extract 0 2 old) =
  bv_or (bv_and v (bv_not (Z_to_bv 64 3))) (bv_and old (Z_to_bv 64 3)).
Proof.
  apply bv64_eq_by_testbit. intros j Hj.
  rewrite bv_bit_bv_set_field by lia.
  rewrite bv_bit_or_64, !bv_bit_and_64, bv_bit_not_64 by lia.
  rewrite tvec_mask.
  replace (0 <=? j)%N with true by (symmetry; apply N.leb_le; lia).
  rewrite N.add_0_l, N.sub_0_r.
  destruct (N.ltb_spec j 2) as [Hlo | Hhi].
  - cbn [andb negb]. rewrite Bool.andb_false_r, Bool.andb_true_r.
    rewrite bv_bit_extract_gen by lia. now rewrite N.add_0_l.
  - cbn [andb negb]. now rewrite Bool.andb_false_r, Bool.andb_true_r, Bool.orb_false_r.
Qed.

Local Lemma tvec_mode_mask_value (old : word64) :
  Z_to_bv 64 (bv_unsigned (bv_extract 0 2 old)) = bv_and old (Z_to_bv 64 3).
Proof.
  apply bv_eq. rewrite bv_and_unsigned, bv_extract_0_unsigned.
  change ((bv_unsigned old mod 4) mod (2 ^ 64) = Z.land (bv_unsigned old) 3).
  change 3 with (Z.ones 2). rewrite Z.land_ones by lia.
  change ((bv_unsigned old mod 4) mod (2 ^ 64) = bv_unsigned old mod 4).
  apply Z.mod_small.
  pose proof (Z.mod_pos_bound (bv_unsigned old) 4 ltac:(lia)). lia.
Qed.

Local Lemma tvec_set_mode_same (v : word64) :
  bv_set_field v 0%N (bv_extract 0 2 v) = v.
Proof.
  apply bv64_eq_by_testbit. intros j Hj.
  rewrite bv_bit_bv_set_field by lia.
  replace (0 <=? j)%N with true by (symmetry; apply N.leb_le; lia).
  rewrite N.add_0_l, N.sub_0_r. cbn [andb].
  destruct (N.ltb_spec j 2) as [Hlo | Hhi]; [|reflexivity].
  rewrite bv_bit_extract_gen by lia. now rewrite N.add_0_l.
Qed.

Local Lemma tvec_get_set_mode (v : word64) (mode : mword 2) :
  bv_extract 0 2 (bv_set_field v 0%N mode) = mode.
Proof.
  transitivity (bv_extract 0 2 (MachineWord.update_slice v 0%N mode)).
  - apply f_equal. symmetry. apply (update_slice_eq_bv_set_field v 0%N 2%N mode). lia.
  - apply (extract_update_slice_same v 0%N 2%N mode). lia.
Qed.

Local Lemma tvec_mode_cases (v : word64) :
  bv_extract 0 2 v = Z_to_bv 2 0 \/ bv_extract 0 2 v = Z_to_bv 2 1 \/
  bv_extract 0 2 v = Z_to_bv 2 2 \/ bv_extract 0 2 v = Z_to_bv 2 3.
Proof.
  pose proof (bv_unsigned_in_range 2 (bv_extract 0 2 v)) as Hv.
  change (0 <= bv_unsigned (bv_extract 0 2 v) < 4) in Hv.
  assert (Hv' : bv_unsigned (bv_extract 0 2 v) = 0 \/ bv_unsigned (bv_extract 0 2 v) = 1 \/
                bv_unsigned (bv_extract 0 2 v) = 2 \/ bv_unsigned (bv_extract 0 2 v) = 3) by lia.
  destruct Hv' as [He | [He | [He | He]]].
  - left. apply bv_eq. exact He.
  - right; left. apply bv_eq. exact He.
  - right; right; left. apply bv_eq. exact He.
  - right; right; right. apply bv_eq. exact He.
Qed.

Local Lemma tvec_mode_direct :
  Sail.trapVectorMode_forwards (Z_to_bv 2 0) = ST.TV_Direct.
Proof. vm_compute; reflexivity. Qed.

Local Lemma tvec_mode_vectored :
  Sail.trapVectorMode_forwards (Z_to_bv 2 1) = ST.TV_Vector.
Proof. vm_compute; reflexivity. Qed.

Local Lemma tvec_mode_reserved2 :
  Sail.trapVectorMode_forwards (Z_to_bv 2 2) = ST.TV_Reserved.
Proof. vm_compute; reflexivity. Qed.

Local Lemma tvec_mode_reserved3 :
  Sail.trapVectorMode_forwards (Z_to_bv 2 3) = ST.TV_Reserved.
Proof. vm_compute; reflexivity. Qed.

Theorem legalize_tvec_rva20s64_agrees (old v : word64) :
  bv_bit old 1 = false ->
  Sail.legalize_tvec old v true 2 true 2 =
  ST.returnM (legalize_xtvec old v).
Proof.
  intro Hold.
  pose proof (stvec_mode_supported_values old Hold) as Hsupported.
  unfold Sail.legalize_tvec, Sail.Mk_Mtvec, legalize_xtvec.
  cbn beta zeta. rewrite (tvec_mode_slice v).
  assert (Hkeep : forall mode : bv 2, bv_extract 0 2 v = mode ->
      bv_or (bv_and v (bv_not (Z_to_bv 64 3))) (Z_to_bv 64 (bv_unsigned mode)) = v).
  { intros mode <-. rewrite tvec_mode_mask_value, <- tvec_update_is_masked. apply tvec_set_mode_same. }
  destruct (tvec_mode_cases v) as [Hnew | [Hnew | [Hnew | Hnew]]]; rewrite Hnew.
  - rewrite tvec_mode_direct.
    cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
    rewrite tvec_mode_slice, Hnew, tvec_mode_direct.
    change (ST.returnM v = ST.returnM
      (bv_or (bv_and v (bv_not (Z_to_bv 64 3))) (Z_to_bv 64 (bv_unsigned (Z_to_bv 2 0))))).
    now rewrite (Hkeep _ Hnew).
  - rewrite tvec_mode_vectored.
    cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
    rewrite tvec_mode_slice, Hnew, tvec_mode_vectored.
    change (ST.returnM v = ST.returnM
      (bv_or (bv_and v (bv_not (Z_to_bv 64 3))) (Z_to_bv 64 (bv_unsigned (Z_to_bv 2 1))))).
    now rewrite (Hkeep _ Hnew).
  - rewrite tvec_mode_reserved2.
    cbn [Sail.xtvec_mode_reserved_behavior ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
    rewrite !tvec_mode_slice, tvec_mode_update, tvec_get_set_mode.
    match goal with
    | |- ?lhs = _ =>
      change (lhs = ST.returnM (bv_or (bv_and v (bv_not (Z_to_bv 64 3))) (bv_and old (Z_to_bv 64 3))))
    end.
    rewrite <- tvec_update_is_masked.
    destruct Hsupported as [HoldMode | HoldMode]; rewrite (tvec_mode_slice old), HoldMode;
      rewrite ?tvec_mode_direct, ?tvec_mode_vectored; reflexivity.
  - rewrite tvec_mode_reserved3.
    cbn [Sail.xtvec_mode_reserved_behavior ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
    rewrite !tvec_mode_slice, tvec_mode_update, tvec_get_set_mode.
    match goal with
    | |- ?lhs = _ =>
      change (lhs = ST.returnM (bv_or (bv_and v (bv_not (Z_to_bv 64 3))) (bv_and old (Z_to_bv 64 3))))
    end.
    rewrite <- tvec_update_is_masked.
    destruct Hsupported as [HoldMode | HoldMode]; rewrite (tvec_mode_slice old), HoldMode;
      rewrite ?tvec_mode_direct, ?tvec_mode_vectored; reflexivity.
Qed.

Definition scalar_tvec_addr (supervisor : bool) : mword 12 :=
  if supervisor then sup_stvec_addr else trap_mtvec_addr.

Definition scalar_tvec_reg (supervisor : bool) : ST.register_bitvector_64 :=
  if supervisor then ST.stvec else ST.mtvec.

Definition scalar_tvec_get (cs : CsrState) (supervisor : bool) : word64 :=
  if supervisor then csr_stvec cs else csr_mtvec cs.

Definition scalar_tvec_lookup (s : ST.regstate) (supervisor : bool) : word64 :=
  ST.register_lookup (ST.R_bitvector_64 (scalar_tvec_reg supervisor)) s.

Definition scalar_tvec_set (s : ST.regstate) (supervisor : bool) (v : word64) : ST.regstate :=
  ST.register_set (ST.R_bitvector_64 (scalar_tvec_reg supervisor)) v s.

Definition R_scalar_tvec (cs : CsrState) (s : ST.regstate) (supervisor : bool) : Prop :=
  scalar_tvec_lookup s supervisor = scalar_tvec_get cs supervisor.

Definition scalar_tvec_operand h immediate operand :=
  if immediate : bool then zext64 operand else read_xreg h operand.

Definition scalar_tvec_source_insn supervisor operand rd immediate : Instr :=
  let addr := scalar_tvec_addr supervisor in
  if immediate : bool then I_CSRImm CsrRW rd operand addr else I_CSRReg CsrRW rd operand addr.

Theorem scalar_source_tvec_write_value cs cs' supervisor value :
  csr_write cs PrivM (scalar_tvec_addr supervisor) value = Some cs' ->
  scalar_tvec_get cs' supervisor = legalize_xtvec (scalar_tvec_get cs supervisor) value.
Proof. destruct supervisor; intros Hwrite; inversion Hwrite; reflexivity. Qed.

Local Lemma scalar_tvec_csr_frame cs cs' supervisor value :
  csr_write cs PrivM (scalar_tvec_addr supervisor) value = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit cs /\
  csr_mip_sw cs' = csr_mip_sw cs /\ sstc_enabled cs' = sstc_enabled cs.
Proof. destruct supervisor; intros Hwrite; inversion Hwrite; repeat split. Qed.

Local Lemma scalar_read_tvec_machine cfg cs irqs mtime supervisor :
  csr_read cfg cs PrivM irqs mtime (scalar_tvec_addr supervisor) =
  Some (scalar_tvec_get cs supervisor).
Proof. destruct supervisor; vm_compute; reflexivity. Qed.

Definition scalar_csrrw_tvec_old h supervisor (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
  else scalar_tvec_get (hart_csr h) supervisor.

Local Lemma scalar_tvec_hart_lookup h s supervisor :
  R_hart h s -> R_scalar_tvec (hart_csr h) s supervisor.
Proof.
  intros Hrel. unfold R_scalar_tvec, scalar_tvec_lookup.
  destruct supervisor; cbn [scalar_tvec_reg scalar_tvec_get].
  - exact (R_hart_stvec _ _ Hrel).
  - exact (R_mc_mtvec _ _ (R_hart_machine_csrs _ _ Hrel)).
Qed.

Local Lemma scalar_tvec_lookup_xreg_other supervisor r x :
  sail_xreg r = Some x ->
  ST.register_beq (ST.R_bitvector_64 x) (ST.R_bitvector_64 (scalar_tvec_reg supervisor)) = false.
Proof.
  intro Hx. apply register_bitvector_64_beq_false.
  pose proof (sail_xreg_ordinal_range r x Hx).
  destruct supervisor; cbn [scalar_tvec_reg ST.num_of_register_bitvector_64]; lia.
Qed.

Local Lemma scalar_tvec_set_hart_frame h s supervisor v cs' :
  R_hart h s ->
  csr_write (hart_csr h) PrivM (scalar_tvec_addr supervisor) v = Some cs' ->
  R_hart (set_csr h cs') (scalar_tvec_set s supervisor (scalar_tvec_get cs' supervisor)).
Proof.
  intros Hrel Hwrite.
  destruct Hrel as [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  assert (Hx' : R_xregs (set_csr h cs') (scalar_tvec_set s supervisor (scalar_tvec_get cs' supervisor))).
  { intro r. specialize (Hx r).
    unfold sail_xread, scalar_tvec_set in *.
    destruct (sail_xreg r) as [x|] eqn:Hr; [|exact Hx].
    rewrite register_lookup_set_other by now apply scalar_tvec_lookup_xreg_other with (r := r).
    exact Hx. }
  destruct supervisor; inversion Hwrite; subst cs'; constructor.
  all: unfold scalar_tvec_set; cbn [scalar_tvec_reg scalar_tvec_get].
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

Theorem scalar_csrrw_tvec_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic supervisor operand rd (immediate : bool) cs' :
  let addr := scalar_tvec_addr supervisor in
  let h_read := set_icache (set_tlb h tlb) ic in
  let src := scalar_tvec_operand h immediate operand in
  let source_insn := scalar_tvec_source_insn supervisor operand rd immediate in
  let old := scalar_csrrw_tvec_old h supervisor rd in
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
  { pose proof (proj1 (scalar_tvec_csr_frame _ _ _ _ Hwrite)) as Hcount.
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
  - unfold old, scalar_csrrw_tvec_old.
    destruct (bool_decide (bv_unsigned rd = 0)); [reflexivity|].
    rewrite Hpriv. apply scalar_read_tvec_machine.
  - now rewrite Hpriv.
Qed.


Local Lemma scalar_tvec_addr_not_mip supervisor :
  @eq_vec 12 (scalar_tvec_addr supervisor)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false.
Proof. destruct supervisor; vm_compute; reflexivity. Qed.

Local Lemma scalar_tvec_addr_not_sip supervisor :
  @eq_vec 12 (scalar_tvec_addr supervisor)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false.
Proof. destruct supervisor; vm_compute; reflexivity. Qed.

Local Lemma scalar_tvec_csr_check_runs fallback s supervisor access :
  (supervisor = true -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result (scalar_tvec_addr supervisor) ST.Machine access)
      s (ST.CSR_Check_OK tt) s tr.
Proof.
  destruct supervisor; intros HS.
  - eapply check_CSR_sup_machine_runs; [apply check_CSR_stvec_machine | exact (HS eq_refl)].
  - apply check_CSR_result_trap_always_ok_runs.
    destruct access; [apply check_CSR_mtvec_machine_read | apply check_CSR_mtvec_machine_write |
                      apply check_CSR_mtvec_machine_rw].
Qed.

Local Lemma scalar_tvec_read_runs fallback s supervisor :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR (scalar_tvec_addr supervisor)) s (scalar_tvec_lookup s supervisor) s tr.
Proof.
  destruct supervisor; intro Hpriv.
  - now apply sail_read_stvec_exact.
  - apply sail_read_mtvec_exact.
Qed.

Local Lemma scalar_tvec_write_runs fallback s supervisor :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  bv_bit (scalar_tvec_lookup s supervisor) 1 = false ->
  forall v, exists f tr, sail_run (with_registers fallback)
    (Sail.write_CSR (scalar_tvec_addr supervisor) v) s (@Values.Ok word64 unit f)
    (scalar_tvec_set s supervisor (legalize_xtvec (scalar_tvec_lookup s supervisor) v)) tr.
Proof.
  intros Hpriv Hold v.
  exists (legalize_xtvec (scalar_tvec_lookup s supervisor) v).
  destruct supervisor.
  - apply sail_write_stvec_exact; [exact Hpriv |].
    change (exists tl, sail_run (with_registers fallback)
      (Sail.legalize_tvec (scalar_tvec_lookup s true) v true 2 true 2) s
      (legalize_xtvec (scalar_tvec_lookup s true) v) s tl).
    rewrite legalize_tvec_rva20s64_agrees by exact Hold. exists []; constructor.
  - apply sail_write_mtvec_exact.
    change (exists tl, sail_run (with_registers fallback)
      (Sail.legalize_tvec (scalar_tvec_lookup s false) v true 2 true 2) s
      (legalize_xtvec (scalar_tvec_lookup s false) v) s tl).
    rewrite legalize_tvec_rva20s64_agrees by exact Hold. exists []; constructor.
Qed.

Theorem scalar_doCSR_tvec_csrrw_runs fallback s supervisor rd src src_zero :
  let old := scalar_tvec_lookup s supervisor in
  let rd_zero := Instances.generic_eq (ST.Regidx rd) Sail.zreg in
  let wb := if rd_zero then Sail.zeros' 64 else old in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  bv_bit old 1 = false ->
  (supervisor = true -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_tvec_addr supervisor) src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW rd_zero src_zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite (scalar_tvec_set s supervisor (legalize_xtvec old src)) rd wb) tr.
Proof.
  cbn zeta. intros Hpriv Hold HS.
  destruct (doCSR_sup_csrrw_machine (scalar_tvec_addr supervisor) (scalar_tvec_reg supervisor)
    legalize_xtvec fallback s rd src src_zero (scalar_tvec_lookup s supervisor) Hpriv
    (scalar_tvec_addr_not_mip supervisor) (scalar_tvec_addr_not_sip supervisor)
    (fun access => scalar_tvec_csr_check_runs fallback s supervisor access HS)
    (scalar_tvec_read_runs fallback s supervisor Hpriv)
    (scalar_tvec_write_runs fallback s supervisor Hpriv Hold)) as [tr Hrun].
  exists tr. destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg); exact Hrun.
Qed.

Theorem scalar_sail_tvec_csrrw_body board mem h s supervisor (operand rd : reg_id) (immediate : bool) cs' :
  let addr := scalar_tvec_addr supervisor in
  let old := scalar_csrrw_tvec_old h supervisor rd in
  let changed := scalar_tvec_set s supervisor (scalar_tvec_get cs' supervisor) in
  let body := sail_xwrite changed rd old in
  let instruction := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate ST.CSRRW in
  let value := scalar_tvec_operand h immediate operand in
  R_hart h s -> hart_priv h = PrivM ->
  bv_bit (scalar_tvec_get (hart_csr h) supervisor) 1 = false ->
  (supervisor = true -> exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  csr_write (hart_csr h) PrivM addr value = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd old) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros addr old changed body instruction value Hrel Hmachine Hmode HS Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  pose proof (scalar_tvec_hart_lookup h s supervisor Hrel) as Hold.
  unfold R_scalar_tvec in Hold.
  assert (Hmode_sail : bv_bit (scalar_tvec_lookup s supervisor) 1 = false) by now rewrite Hold.
  set (src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  set (src_zero := if immediate then @eq_vec 5 operand (Sail.zeros' 5)
    else Instances.generic_eq (ST.Regidx operand) Sail.zreg).
  assert (Hvalue : scalar_tvec_get cs' supervisor = legalize_xtvec (scalar_tvec_lookup s supervisor) src).
  { rewrite Hold, (scalar_source_tvec_write_value _ _ _ _ Hwrite).
    destruct immediate; [reflexivity | apply f_equal; exact (R_hart_xregs _ _ Hrel operand)]. }
  destruct (scalar_doCSR_tvec_csrrw_runs reject_effects s supervisor rd src src_zero Hpriv Hmode_sail HS)
    as (tdo & Hdo).
  assert (Hbody : sail_xwrite (scalar_tvec_set s supervisor (legalize_xtvec (scalar_tvec_lookup s supervisor) src)) rd
    (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
     else scalar_tvec_lookup s supervisor) = body).
  { unfold body, changed, old, scalar_csrrw_tvec_old.
    assert (Hrd : Instances.generic_eq (ST.Regidx rd) Sail.zreg = bool_decide (bv_unsigned rd = 0))
      by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero rd).
    rewrite Hrd, <- Hvalue, Hold.
    assert (Hzero : Sail.zeros' 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
    now rewrite Hzero. }
  change (sail_run (with_registers reject_effects)
    (Sail.doCSR addr src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) src_zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite (scalar_tvec_set s supervisor (legalize_xtvec (scalar_tvec_lookup s supervisor) src)) rd
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
       else scalar_tvec_lookup s supervisor)) tdo) in Hdo.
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
    + apply R_hart_write_xreg. now apply scalar_tvec_set_hart_frame with (v := value).
    + rewrite xwrite_preserves_sail_nextpc. unfold sail_nextpc, scalar_tvec_set.
      rewrite register_lookup_set_other by (destruct supervisor; reflexivity). reflexivity.
Qed.
