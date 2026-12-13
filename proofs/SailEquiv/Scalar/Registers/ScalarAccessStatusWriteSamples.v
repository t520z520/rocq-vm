(** * Configured mstatus and sstatus write checks at the reset CSR profile *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge
  HartStateEquiv MachineRegisterEquiv CsrEquiv_Mstatus.
From RocqVMProofs.SailEquiv Require MulEquiv_DecodeRun.

Import ListNotations.
Open Scope Z_scope.

(** The existing evaluator handles only reads of the configured misa. *)
Local Lemma configured_status_lift {A} fallback s (program : ST.M A) (value : A) :
  ST.register_lookup (ST.R_bitvector_64 ST.misa) s = rva20s64_misa ->
  (exists tr, sail_run MulEquiv_DecodeRun.decode_misa_handler program tt value tt tr) ->
  exists tr, sail_run (with_registers fallback) program s value s tr.
Proof.
  intros Hmisa [tr Hrun]. exists tr.
  eapply (sail_run_embed MulEquiv_DecodeRun.decode_misa_handler (with_registers fallback) (fun _ => s)).
  - intros U oc st v st' Hhandle.
    destruct oc; cbn [MulEquiv_DecodeRun.decode_misa_handler] in Hhandle; try discriminate.
    destruct reg; cbn [MulEquiv_DecodeRun.decode_misa_handler] in Hhandle; try discriminate.
    destruct r; cbn [MulEquiv_DecodeRun.decode_misa_handler] in Hhandle; try discriminate.
    inversion Hhandle; subst.
    cbn [with_registers]. rewrite Hmisa. reflexivity.
  - exact Hrun.
Qed.

Theorem sail_configured_status_virtual_memory fallback s :
  ST.register_lookup (ST.R_bitvector_64 ST.misa) s = rva20s64_misa ->
  exists tr, sail_run (with_registers fallback) (Sail.virtual_memory_supported tt) s true s tr.
Proof.
  intro Hmisa. eapply configured_status_lift; [exact Hmisa |].
  eexists. eapply run_sail_sound with (fuel := 16%nat). vm_compute. reflexivity.
Qed.

Theorem sail_configured_status_nominal_privilege fallback s (requested previous : mword 2) :
  ST.register_lookup (ST.R_bitvector_64 ST.misa) s = rva20s64_misa ->
  exists tr, sail_run (with_registers fallback) (Sail.legalize_nominal_privLevel requested previous) s
    (if bool_decide (bv_unsigned requested = 2) then Z_to_bv 2 0 else requested) s tr.
Proof.
  intro Hmisa. eapply configured_status_lift; [exact Hmisa |].
  pose proof (bv_unsigned_in_range 2 requested) as Hrange.
  change (0 <= bv_unsigned requested < 4) in Hrange.
  assert (Hcases : bv_unsigned requested = 0 \/ bv_unsigned requested = 1 \/
    bv_unsigned requested = 2 \/ bv_unsigned requested = 3) by lia.
  destruct Hcases as [Hraw | [Hraw | [Hraw | Hraw]]].
  all: let value := match type of Hraw with _ = ?value => constr:(value) end in
    replace requested with (Z_to_bv 2 value) by (rewrite <- Hraw; apply Z_to_bv_bv_unsigned).
  all: eexists; eapply run_sail_sound with (fuel := 16%nat); vm_compute; reflexivity.
Qed.

Local Definition status_write_addr (supervisor : bool) :=
  if supervisor then sstatus_addr else mstatus_addr.

Local Definition status_source_write_result (supervisor : bool) (old value : word64) : word64 :=
  if supervisor then sstatus_write_val old value else legalize_mstatus old value.

Local Definition status_sail_legalize (supervisor : bool) (old value : word64) : ST.M word64 :=
  if supervisor then Sail.legalize_sstatus old value false else Sail.legalize_mstatus old value.

Inductive reset_status_write_sample :=
  | StatusWriteZero
  | StatusWriteAllBits
  | StatusWriteReservedMpp.

Definition reset_status_write_value sample : word64 :=
  match sample with
  | StatusWriteZero => Z_to_bv 64 0
  | StatusWriteAllBits => Z_to_bv 64 0xffffffffffffffff
  | StatusWriteReservedMpp => Z_to_bv 64 0xfffffffffffff7ff
  end.

Local Lemma sail_configured_reset_status_legalize fallback s supervisor sample :
  ST.register_lookup (ST.R_bitvector_64 ST.misa) s = rva20s64_misa ->
  let old := csr_mstatus init_csr_state in
  let value := reset_status_write_value sample in
  exists tr, sail_run (with_registers fallback) (status_sail_legalize supervisor old value) s
    (status_source_write_result supervisor old value) s tr.
Proof.
  intro Hmisa. cbn zeta. eapply configured_status_lift; [exact Hmisa |].
  destruct supervisor, sample;
    eexists; eapply run_sail_sound with (fuel := 32%nat); vm_compute; reflexivity.
Qed.

Theorem source_and_sail_reset_status_write_samples fallback pc dtb hid s supervisor sample :
  let addr := status_write_addr supervisor in
  let value := reset_status_write_value sample in
  R_hart (init_hart_state pc dtb hid) s ->
  exists cs' tr,
    csr_write init_csr_state PrivM addr value = Some cs' /\
    sail_run (with_registers fallback) (Sail.write_CSR addr value) s
      (@Values.Ok word64 unit
        (if supervisor then get_sstatus cs' else csr_mstatus cs'))
      (ST.register_set mstatus_reg (csr_mstatus cs') s) tr.
Proof.
  intros addr value Hhart.
  assert (Hmisa : ST.register_lookup (ST.R_bitvector_64 ST.misa) s = rva20s64_misa).
  { exact (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hhart)). }
  assert (Hold : ST.register_lookup mstatus_reg s = csr_mstatus init_csr_state).
  { exact (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)). }
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { exact (R_hart_privilege _ _ Hhart). }
  assert (Hsource : exists cs', csr_write init_csr_state PrivM addr value = Some cs' /\
    csr_mstatus cs' = status_source_write_result supervisor (csr_mstatus init_csr_state) value).
  { destruct supervisor; eexists; split; reflexivity. }
  destruct Hsource as (cs' & Hwrite & Hstored).
  pose proof (sail_configured_reset_status_legalize fallback s supervisor sample Hmisa) as Hlegal.
  change (exists tr, sail_run (with_registers fallback)
    (status_sail_legalize supervisor (csr_mstatus init_csr_state) value) s
    (status_source_write_result supervisor (csr_mstatus init_csr_state) value) s tr) in Hlegal.
  rewrite <- Hstored, <- Hold in Hlegal.
  destruct supervisor.
  - destruct (sail_write_sstatus_exact fallback s value (csr_mstatus cs') Hpriv Hlegal) as [tr Hrun].
    exists cs', tr. split; [exact Hwrite|].
    assert (Hview : @subrange_vec_dec 64 (sstatus_lower_val (csr_mstatus cs')) 63 0 =
      get_sstatus cs').
    { unfold get_sstatus. rewrite Hstored. destruct sample; apply bv_eq; vm_compute; reflexivity. }
    now rewrite Hview in Hrun.
  - destruct (sail_write_mstatus_exact fallback s value (csr_mstatus cs') Hlegal) as [tr Hrun].
    exists cs', tr. split; [exact Hwrite|].
    assert (Hview : mstatus_read_val (csr_mstatus cs') = csr_mstatus cs').
    { rewrite Hstored. destruct sample; apply bv_eq; vm_compute; reflexivity. }
    now rewrite Hview in Hrun.
Qed.

(** XS is not writable by the source CSR instructions and is clear at reset.
    If XS starts at Dirty, the configured Sail path clears it while the
    source masks preserve it. This example does not assume reset reachability. *)
Theorem configured_status_stale_xs_mismatch fallback s (supervisor : bool) :
  ST.register_lookup (ST.R_bitvector_64 ST.misa) s = rva20s64_misa ->
  let old := Z_to_bv 64 0x0000000a00018000 in
  let value := Z_to_bv 64 0 in
  exists next tr,
    sail_run (with_registers fallback) (status_sail_legalize supervisor old value) s next s tr /\
    status_source_write_result supervisor old value <> next.
Proof.
  intros Hmisa old value.
  exists mstatus_hardwired_uxl_sxl.
  assert (Hrun : exists tr, sail_run (with_registers fallback)
    (status_sail_legalize supervisor old value) s mstatus_hardwired_uxl_sxl s tr).
  { eapply configured_status_lift; [exact Hmisa |].
    destruct supervisor;
      eexists; eapply run_sail_sound with (fuel := 32%nat); vm_compute; reflexivity. }
  destruct Hrun as [tr Hrun]. exists tr. split; [exact Hrun|].
  destruct supervisor; intro Heq; apply (f_equal (@bv_unsigned 64)) in Heq;
    vm_compute in Heq; discriminate.
Qed.
