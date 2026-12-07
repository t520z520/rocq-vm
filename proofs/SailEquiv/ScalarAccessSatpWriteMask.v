(** * Configured RV64 SATP legalization. *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import list decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  CsrEquiv_PlainRw CsrEquiv_SupervisorVecSatp PrivEquiv_MretSret IrqEquivMtiComposition.

Import ListNotations.
Open Scope Z_scope.

Local Lemma satp_update_extracted_field (word : word64) (off width : N) :
  (off + width <= 64)%N ->
  MachineWord.update_slice word off (bv_extract off width word) = word.
Proof.
  intro Hwidth. apply bv64_eq_by_testbit. intros j Hj.
  rewrite update_slice_eq_bv_set_field, bv_bit_bv_set_field by assumption.
  destruct (N.leb_spec off j); destruct (N.ltb_spec j (off + width)%N); try reflexivity.
  rewrite bv_bit_extract_gen by lia.
  now replace (off + (j - off))%N with j by lia.
Qed.

Local Lemma satp_full_slice16 (word : mword 16) : @subrange_vec_dec 16 word 15 0 = word.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl. unfold to_word_idx, MachineWord.slice.
  rewrite MachineWord.cast_idx_refl.
  apply bv_eq. rewrite bv_extract_0_unsigned. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma satp_full_slice44 (word : mword 44) : @subrange_vec_dec 44 word 43 0 = word.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl. unfold to_word_idx, MachineWord.slice.
  rewrite MachineWord.cast_idx_refl.
  apply bv_eq. rewrite bv_extract_0_unsigned. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma satp_zext16_identity (word : mword 16) : @Sail.zero_extend' 16 16 word = word.
Proof.
  apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
  cbn. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma satp_zext44_identity (word : mword 44) : @Sail.zero_extend' 44 44 word = word.
Proof.
  apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
  cbn. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma satp_asid_full_width (word : word64) :
  Sail._update_Satp64_Asid word
    (Sail.zero_extend' 16 (subrange_vec_dec (Sail._get_Satp64_Asid word)
      (Sail.asidlen - 1) 0)) = word.
Proof.
  change (Sail.asidlen - 1) with 15.
  rewrite satp_full_slice16, satp_zext16_identity.
  unfold Sail._update_Satp64_Asid, Sail._get_Satp64_Asid, update_subrange_vec_dec, subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx. rewrite !MachineWord.cast_idx_refl.
  change (MachineWord.update_slice word 44%N (bv_extract 44%N 16%N word) = word).
  apply satp_update_extracted_field. lia.
Qed.

Local Lemma satp_ppn_full_width (word : word64) :
  Sail._update_Satp64_PPN word
    (Sail.zero_extend' 44 (subrange_vec_dec (Sail._get_Satp64_PPN word)
      (Z.min (Sail.physaddr_bits - Sail.pagesize_bits) 44 - 1) 0)) = word.
Proof.
  change (Z.min (Sail.physaddr_bits - Sail.pagesize_bits) 44 - 1) with 43.
  rewrite satp_full_slice44, satp_zext44_identity.
  unfold Sail._update_Satp64_PPN, Sail._get_Satp64_PPN, update_subrange_vec_dec, subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx. rewrite !MachineWord.cast_idx_refl.
  change (MachineWord.update_slice word 0%N (bv_extract 0%N 44%N word) = word).
  apply satp_update_extracted_field. lia.
Qed.

Local Lemma satp_mode_field (word : word64) :
  Sail._get_Satp64_Mode word = bv_extract 60 4 word.
Proof.
  unfold Sail._get_Satp64_Mode, subrange_vec_dec.
  rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  reflexivity.
Qed.

Local Lemma satp_or_false (m : ST.M bool) :
  ST.Defs.or_boolM (ST.returnM false) m = m.
Proof. reflexivity. Qed.

Local Definition satp_configured_mode_run (old value : word64) (bits : mword 4) : ST.M word64 :=
  ST.Defs.bind (Sail.satpMode_of_bits ST.RV64 bits) (fun mode =>
    match mode with
    | Some ST.Bare => ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S)
        (fun enabled => ST.returnM (if enabled then value else old))
    | Some ST.Sv39 => ST.returnM value
    | _ => ST.returnM old
    end).

Local Ltac finish_configured_satp_mode HS bits Hmode :=
  let n := match type of Hmode with ?n = _ => constr:(n) end in
  let n := eval cbv in n in
  let Hbits := fresh in
  assert (Hbits : bits = Z_to_bv 4 n) by (apply bv_eq; symmetry; exact Hmode);
  rewrite Hbits;
  let decoded := eval vm_compute in
    (if Z.eqb n 0 then Some ST.Bare
     else if Z.eqb n 8 then Some ST.Sv39
     else if Z.eqb n 9 then Some ST.Sv48
     else if Z.eqb n 10 then Some ST.Sv57 else None) in
  change (Sail.satpMode_of_bits ST.RV64 (Z_to_bv 4 n)) with (ST.returnM decoded);
  try rewrite bind_returnM_m;
  let accept := eval vm_compute in (bool_decide (bv_unsigned (Z_to_bv 4 n) = 0 \/ bv_unsigned (Z_to_bv 4 n) = 8)) in
  change (bool_decide (bv_unsigned (Z_to_bv 4 n) = 0 \/ bv_unsigned (Z_to_bv 4 n) = 8)) with accept;
  cbn beta iota zeta;
  first [solve [constructor] |
    solve [eapply sail_run_bind; [exact HS | cbn beta iota zeta; constructor]] |
    match goal with |- ?g => idtac "SATP mode:" n "remaining goal:" g end; fail 1].

Local Lemma satp_configured_mode_runs fallback s old value bits trace_of_s :
  sail_run (with_registers fallback) (Sail.currentlyEnabled ST.Ext_S)
    s true s trace_of_s ->
  exists trace, sail_run (with_registers fallback) (satp_configured_mode_run old value bits) s
    (if bool_decide (bv_unsigned bits = 0 \/ bv_unsigned bits = 8) then value else old) s trace.
Proof.
  intro HS. unfold satp_configured_mode_run.
  assert (Hmode : In (bv_unsigned bits) (seqZ 0 16)).
  { rewrite <- list_elem_of_In, elem_of_seqZ.
    exact (bv_unsigned_in_range 4 bits). }
  cbn in Hmode.
  do 16 (destruct Hmode as [Hcase|Hmode];
    [eexists; finish_configured_satp_mode HS bits Hcase |]).
  contradiction.
Qed.

Theorem sail_legalize_satp_configured_agrees fallback s old value :
  (exists trace, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s trace) ->
  exists trace, sail_run (with_registers fallback)
    (Sail.legalize_satp ST.RV64 false old value) s (legalize_satp old value) s trace.
Proof.
  intros (s_trace & HS).
  assert (Hbare : Sail.currentlyEnabled ST.Ext_Svbare = Sail.currentlyEnabled ST.Ext_S)
    by (vm_compute; reflexivity).
  assert (H39 : Sail.currentlyEnabled ST.Ext_Sv39 = Sail.currentlyEnabled ST.Ext_S)
    by (vm_compute; reflexivity).
  assert (H48 : Sail.currentlyEnabled ST.Ext_Sv48 = ST.returnM false)
    by (vm_compute; reflexivity).
  assert (H57 : Sail.currentlyEnabled ST.Ext_Sv57 = ST.returnM false)
    by (vm_compute; reflexivity).
  unfold Sail.legalize_satp, Sail.Mk_Satp64.
  cbn beta iota zeta.
  rewrite satp_asid_full_width, satp_ppn_full_width, H39, H48, H57, Hbare, satp_mode_field.
  destruct (satp_configured_mode_runs fallback s old value (bv_extract 60 4 value)
    s_trace HS) as (mode_trace & Hmode).
  exists (s_trace ++ mode_trace)%list.
  eapply sail_run_bind; [exact HS |].
  cbn beta iota zeta.
  do 2 (rewrite bind_returnM_m; cbn beta iota zeta).
  rewrite satp_or_false.
  exact Hmode.
Qed.

Theorem sail_supervisor_architecture_rv64_runs fallback s :
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) =
    MachineWord.N_to_word 2 2 ->
  exists tr, sail_run (with_registers fallback) (Sail.architecture ST.Supervisor) s ST.RV64 s tr.
Proof.
  intro Hsxl. unfold Sail.architecture.
  eexists. eapply SailRunNext; [reflexivity |].
  cbn beta. rewrite Hsxl. constructor.
Qed.

Theorem source_and_sail_satp_write_agree fallback cs s value :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) =
    MachineWord.N_to_word 2 2 ->
  ST.register_lookup sup_satp_reg s = csr_satp cs ->
  (exists trace, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s trace) ->
  exists cs' trace,
    csr_write cs PrivM sup_satp_addr value = Some cs' /\
    sail_run (with_registers fallback) (Sail.write_CSR sup_satp_addr value) s
      (@Values.Ok word64 unit (csr_satp cs'))
      (ST.register_set sup_satp_reg (csr_satp cs') s) trace.
Proof.
  intros Hpriv Hsxl Hsatp HS.
  assert (Hsource : exists cs',
    csr_write cs PrivM sup_satp_addr value = Some cs' /\
    csr_satp cs' = legalize_satp (csr_satp cs) value).
  { eexists. split; reflexivity. }
  destruct Hsource as (cs' & Hwrite & Hresult).
  assert (Harch : exists ta, sail_run (with_registers fallback)
    (Sail.architecture ST.Supervisor) s ST.RV64 s ta).
  { exact (sail_supervisor_architecture_rv64_runs fallback s Hsxl). }
  assert (Hlegal : exists trace, sail_run (with_registers fallback)
    (Sail.legalize_satp ST.RV64 false (ST.register_lookup sup_satp_reg s) value)
    s (csr_satp cs') s trace).
  { rewrite Hresult, <- Hsatp. now apply sail_legalize_satp_configured_agrees. }
  destruct (sail_write_satp_exact fallback s value (csr_satp cs') Hpriv Harch Hlegal) as (trace & Hrun).
  exists cs', trace. split; assumption.
Qed.
