(** * Configured machine status CSR write and CSRRW instruction runs *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge XRegBridge
  MachineRegisterEquiv CsrExecCore CsrEquiv_DecodeMscratch CsrEquiv_Mstatus
  CsrEquiv_TrapCsrs CsrEquiv_SupervisorVecSatp PrivEquiv_MretSret
  BoardMstatusWriteProfile BoardMstatusSdPreservation ScalarAccessSstatusView
  ScalarAccessMachineMstatusRead ScalarAccessMachineSstatusRead ScalarAccessMstatusWriteLegalize.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_machine_status_addr (supervisor : bool) :=
  if supervisor then sstatus_addr else mstatus_addr.

Definition scalar_machine_status_written_value (supervisor : bool) (old value : word64) : word64 :=
  if supervisor then sstatus_write_val old value else legalize_mstatus old value.

Definition scalar_machine_status_read_value (supervisor : bool) (word : word64) : word64 :=
  if supervisor then bv_and (mstatus_sync_sd word) sstatus_read_mask else mstatus_sync_sd word.

Local Definition scalar_machine_status_sail_readback (supervisor : bool) (word : word64) : word64 :=
  if supervisor then sstatus_lower_val word else mstatus_read_val word.

Local Lemma scalar_machine_status_sstatus_fixed word :
  mstatus_configured_fixed_fields word -> sstatus_fixed_fields_clear word.
Proof.
  intro Hfixed. unfold sstatus_fixed_fields_clear. repeat split;
    apply Hfixed; cbn [mstatus_configured_fixed_indices In];
    repeat first [left; reflexivity | right].
Qed.

Local Lemma scalar_machine_status_mstatus_read_profile word :
  mstatus_configured_fixed_fields word ->
  mstatus_sync_sd word = word ->
  machine_mstatus_read_profile word.
Proof.
  intros Hfixed Hsd. split; [|exact Hsd].
  apply Hfixed. cbn [mstatus_configured_fixed_indices In].
  repeat first [left; reflexivity | right].
Qed.

Theorem sail_configured_machine_status_write_raw fallback s supervisor value :
  let old := ST.register_lookup mstatus_reg s in
  let new := scalar_machine_status_written_value supervisor old value in
  ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  mstatus_configured_fixed_fields old ->
  bv_unsigned (bv_extract 11 2 old) <> 2 ->
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR (scalar_machine_status_addr supervisor) value) s
    (@Values.Ok word64 unit (scalar_machine_status_sail_readback supervisor new))
    (ST.register_set mstatus_reg new s) tr.
Proof.
  intros old new Hmisa Hpriv Hfixed Hmpp.
  destruct supervisor.
  - destruct (sail_write_sstatus_exact fallback s value new Hpriv
      (sail_configured_sstatus_legalize_agrees fallback s old value Hmisa Hfixed Hmpp))
      as (tr & Hrun).
    exists tr. rewrite slice_full64 in Hrun. exact Hrun.
  - exact (sail_write_mstatus_exact fallback s value new
      (sail_configured_mstatus_legalize_agrees fallback s old value Hmisa Hfixed)).
Qed.

Theorem source_and_sail_configured_machine_status_write fallback cs cs' s supervisor value :
  let addr := scalar_machine_status_addr supervisor in
  R_machine_csrs cs s ->
  ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  mstatus_configured_fixed_fields (csr_mstatus cs) ->
  bv_unsigned (bv_extract 11 2 (csr_mstatus cs)) <> 2 ->
  csr_write cs PrivM addr value = Some cs' ->
  exists tr, sail_run (with_registers fallback) (Sail.write_CSR addr value) s
    (@Values.Ok word64 unit (scalar_machine_status_read_value supervisor (csr_mstatus cs')))
    (ST.register_set mstatus_reg (csr_mstatus cs') s) tr.
Proof.
  intros addr Hrel Hmisa Hpriv Hfixed Hmpp Hwrite.
  assert (Hold : ST.register_lookup mstatus_reg s = csr_mstatus cs)
    by exact (R_mc_mstatus cs s Hrel).
  assert (Hstored : csr_mstatus cs' =
    scalar_machine_status_written_value supervisor (csr_mstatus cs) value).
  { destruct supervisor; inversion Hwrite; reflexivity. }
  assert (Hnew_fixed : mstatus_configured_fixed_fields (csr_mstatus cs')).
  { intros bit Hin.
    exact (BoardMstatusWriteProfile.csr_write_preserves_fixed_status bit Hin cs PrivM addr value cs'
      Hwrite (Hfixed bit Hin)). }
  assert (Hnew_sd : mstatus_sync_sd (csr_mstatus cs') = csr_mstatus cs').
  { rewrite Hstored. destruct supervisor; unfold scalar_machine_status_written_value.
    - unfold sstatus_write_val. apply mstatus_sync_sd_idempotent.
    - unfold legalize_mstatus. apply mstatus_sync_sd_idempotent. }
  assert (Hraw_fixed : mstatus_configured_fixed_fields (ST.register_lookup mstatus_reg s))
    by now rewrite Hold.
  assert (Hraw_mpp : bv_unsigned (bv_extract 11 2 (ST.register_lookup mstatus_reg s)) <> 2)
    by now rewrite Hold.
  destruct (sail_configured_machine_status_write_raw fallback s supervisor value
    Hmisa Hpriv Hraw_fixed Hraw_mpp) as (tr & Hrun).
  cbn zeta in Hrun. rewrite Hold, <- Hstored in Hrun.
  assert (Hview : scalar_machine_status_sail_readback supervisor (csr_mstatus cs') =
    scalar_machine_status_read_value supervisor (csr_mstatus cs')).
  { destruct supervisor; unfold scalar_machine_status_sail_readback, scalar_machine_status_read_value.
    - exact (sail_sstatus_view_agrees cs' (scalar_machine_status_sstatus_fixed _ Hnew_fixed) Hnew_sd).
    - apply ScalarAccessMachineMstatusRead.scalar_mstatus_read_value_agrees.
      now apply scalar_machine_status_mstatus_read_profile. }
  exists tr. now rewrite Hview in Hrun.
Qed.

Local Lemma sail_machine_status_read_run fallback s supervisor :
  let old := ST.register_lookup mstatus_reg s in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  mstatus_configured_fixed_fields old ->
  mstatus_sync_sd old = old ->
  exists tr, sail_run (with_registers fallback) (Sail.read_CSR (scalar_machine_status_addr supervisor))
    s (scalar_machine_status_read_value supervisor old) s tr.
Proof.
  intros old Hpriv Hfixed Hsd.
  destruct supervisor.
  - apply ScalarAccessMachineSstatusRead.scalar_sstatus_read_runs; [exact Hpriv|].
    exact (conj (scalar_machine_status_sstatus_fixed _ Hfixed) Hsd).
  - apply ScalarAccessMachineMstatusRead.scalar_mstatus_read_runs.
    now apply scalar_machine_status_mstatus_read_profile.
Qed.

Local Lemma sail_machine_status_access_run fallback s supervisor access :
  ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa ->
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result (scalar_machine_status_addr supervisor) ST.Machine access)
    s (ST.CSR_Check_OK tt) s tr.
Proof.
  intro Hmisa. destruct supervisor.
  - apply check_CSR_sup_machine_runs.
    + destruct access; vm_compute; reflexivity.
    + apply sail_misa_s_enabled_run. rewrite Hmisa. reflexivity.
  - apply check_CSR_result_trap_always_ok_runs.
    destruct access; vm_compute; reflexivity.
Qed.

Theorem sail_configured_machine_status_csrrw fallback s supervisor operand rd (immediate : bool) :
  let old := ST.register_lookup mstatus_reg s in
  let src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand in
  let new := scalar_machine_status_written_value supervisor old src in
  let wb := if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
    else scalar_machine_status_read_value supervisor old in
  let insn := sail_csr_decoded (scalar_machine_status_addr supervisor) operand rd immediate ST.CSRRW in
  ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  mstatus_configured_fixed_fields old ->
  bv_unsigned (bv_extract 11 2 old) <> 2 ->
  mstatus_sync_sd old = old ->
  exists tr, sail_run (with_registers fallback) (Sail.execute insn)
    s Sail.RETIRE_SUCCESS (sail_xwrite (ST.register_set mstatus_reg new s) rd wb) tr.
Proof.
  intros old src new wb insn Hmisa Hpriv Hfixed Hmpp Hsd.
  set (addr := scalar_machine_status_addr supervisor).
  set (src_zero := if immediate then @eq_vec 5 operand (Sail.zeros' 5)
    else Instances.generic_eq (ST.Regidx operand) Sail.zreg).
  assert (H344 : @eq_vec 12 addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false)
    by (destruct supervisor; reflexivity).
  assert (H144 : @eq_vec 12 addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false)
    by (destruct supervisor; reflexivity).
  assert (Hwrite : forall v, exists result tr, sail_run (with_registers fallback)
    (Sail.write_CSR addr v) s (@Values.Ok word64 unit result)
    (ST.register_set mstatus_reg (scalar_machine_status_written_value supervisor old v) s) tr).
  { intro v. destruct (sail_configured_machine_status_write_raw fallback s supervisor v
      Hmisa Hpriv Hfixed Hmpp) as (tr & Hrun).
    eexists _, tr. exact Hrun. }
  destruct (doCSR_csrrw_factored_machine addr ST.mstatus (scalar_machine_status_written_value supervisor)
    fallback s rd src src_zero old (scalar_machine_status_read_value supervisor old)
    Hpriv H344 H144 (fun access => sail_machine_status_access_run fallback s supervisor access Hmisa)
    (sail_machine_status_read_run fallback s supervisor Hpriv Hfixed Hsd) Hwrite) as (tr & Hdo).
  assert (Hslot : (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
    then sail_xwrite (ST.register_set mstatus_reg new s) rd (Sail.zeros' 64)
    else sail_xwrite (ST.register_set mstatus_reg new s) rd
      (scalar_machine_status_read_value supervisor old)) =
    sail_xwrite (ST.register_set mstatus_reg new s) rd wb).
  { unfold wb. destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg); reflexivity. }
  change (sail_run (with_registers fallback)
    (Sail.doCSR addr src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) src_zero))
    s Sail.RETIRE_SUCCESS
    (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
     then sail_xwrite (ST.register_set mstatus_reg new s) rd (Sail.zeros' 64)
     else sail_xwrite (ST.register_set mstatus_reg new s) rd
       (scalar_machine_status_read_value supervisor old)) tr) in Hdo.
  rewrite Hslot in Hdo.
  destruct immediate.
  - exact (execute_csr_imm_from_doCSR fallback s addr operand rd ST.CSRRW _ tr Hdo).
  - exact (execute_csr_reg_from_doCSR fallback s addr operand rd ST.CSRRW _ tr Hdo).
Qed.
