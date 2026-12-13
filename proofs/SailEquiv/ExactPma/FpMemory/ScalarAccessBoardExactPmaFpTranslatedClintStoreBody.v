(** * Generated aligned FSW/FSD body after a successful translated device store *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR FloatOps Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailScalarPhysicalBus IrqEquivTimerProfile
  HartStateEquiv PmpEquiv ScalarAccessExecuteStore ScalarAccessVirtualEntry
  ScalarAccessFpStoreExecution ScalarAccessFpLoadExecution FloatEquiv_Freg
  ScalarAccessPmaRangeComposition.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

(** The accepted CLINT source helper supplies the successful virtual write;
    this theorem completes that run with the generated FP source read and
    FSW/FSD instruction sequencing. *)
Theorem scalar_exact_board_translated_aligned_fp_clint_store_body
    h fmt (imm : bv 12) (rs : reg_id) (src : freg_id) entry mem written t_write :
  let w := scalar_fp_access_width fmt in
  let value := read_freg h src in
  R_hart h entry ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm)
      (width_bytes_Z w) (scalar_store_payload w value) (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Ok true) (written, mem) t_write ->
  exists trace,
    sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
      (entry, mem) Sail.RETIRE_SUCCESS (written, mem) trace.
Proof.
  intros w value Hhart Hvirtual.
  destruct (fp_rF_bits_runs reject_effects entry src) as (t_read & Hread).
  pose proof (R_hart_freg _ _ src Hhart) as Hfreg.
  change (value = sail_fread2 entry src) in Hfreg.
  rewrite <- Hfreg in Hread.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hread) as Hphysical_read.
  destruct fmt; eexists;
    cbn [scalar_sail_fp_store Sail.execute Sail.execute_STORE_FP].
  all: eapply sail_run_bind; [apply assert_true_run |].
  all: cbn beta.
  all: eapply sail_run_bind; [exact Hphysical_read |].
  all: cbn beta zeta.
  all: eapply sail_run_bind; [exact Hvirtual | constructor].
Qed.

(** Compose the explicit translated address run supplied by the accepted
    CLINT helper with Sail's access-info and effective-address setup. *)
Theorem scalar_exact_board_translated_aligned_fp_clint_store_body_from_addr
    h fmt (imm : bv 12) (rs : reg_id) (src : freg_id) entry mem written
    t_info t_addr t_write :
  let w := scalar_fp_access_width fmt in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let value := read_freg h src in
  R_hart h entry ->
  sail_run handle (Sail.default_access_info (ST.Store ST.Data))
    (entry, mem) ai (entry, mem) t_info ->
  sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs)
    (@Sail.sign_extend' 12 64 imm) (ST.Store ST.Data) ai (width_bytes_Z w))
    (entry, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr
      (bv_add (read_xreg h rs) (sext64 imm)))) (entry, mem) t_addr ->
  sail_run handle (Sail.vmem_write_addr
    (ST.Virtaddr (bv_add (read_xreg h rs) (sext64 imm))) (width_bytes_Z w)
    (scalar_store_payload w value) (ST.Store ST.Data) ai false false false)
    (entry, mem) (Values.Ok true) (written, mem) t_write ->
  exists trace,
    sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
      (entry, mem) Sail.RETIRE_SUCCESS (written, mem) trace.
Proof.
  intros w cs eff ai value Hhart Hinfo Haddr Hwrite.
  assert (Hno_extra : forall T (error : ST.exception) st,
    handle T (SI.ExtraOutcome error) st = None).
  { intros T error [regs physical]. reflexivity. }
  assert (Hexplicit : sail_run handle
    (Sail.vmem_write_explicit (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm)
      (width_bytes_Z w) (scalar_store_payload w value) (ST.Store ST.Data) ai false false false)
    (entry, mem) (Values.Ok true) (written, mem) (t_addr ++ t_write)).
  { eapply sail_vmem_write_explicit_success; eassumption. }
  assert (Hvirtual : sail_run handle
    (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm)
      (width_bytes_Z w) (scalar_store_payload w value) (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Ok true) (written, mem) (t_info ++ (t_addr ++ t_write))).
  { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo | exact Hexplicit]. }
  eapply scalar_exact_board_translated_aligned_fp_clint_store_body; eauto.
Qed.
