(** * Compose a successful generated virtual write into RV64I STORE *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ScalarAccessVirtualEntry
  BoundaryOutcomeAgreement.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Local Lemma bind_return_defs {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.Defs.returnm (E := ST.exception) a) k = k a.
Proof. reflexivity. Qed.

Definition scalar_store_payload (w : AccessWidth) (source : mword 64)
    : mword (8 * width_bytes_Z w) :=
  autocast (T := mword)
    (@subrange_vec_dec 64 source (width_bytes_Z w * 8 - 1) 0).

(* The virtual-write premise includes generated address calculation, access
   checks, and the complete split/write loop. Its privilege is unrestricted.
   This theorem supplies the outer RV64I instruction sequencing and proves
   that the source register is read and truncated to the encoded store width. *)
Theorem sail_execute_store_from_vmem_write {S}
    (handle : effect_handler_on S)
    (imm : mword 12) (rs1 rs2 : ST.regidx) (w : AccessWidth)
    (source : mword 64) (stored : bool) state state1 state2
    tread twrite :
  sail_run handle (Sail.rX_bits rs2) state source state1 tread ->
  sail_run handle
    (Sail.vmem_write rs1 (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      (scalar_store_payload w source) (ST.Store ST.Data) false false false)
    state1 (Values.Ok stored) state2 twrite ->
  exists trace,
    sail_run handle
      (Sail.execute_STORE imm rs2 rs1 (width_bytes_Z w))
      state Sail.RETIRE_SUCCESS state2 trace /\
    trace = (tread ++ twrite)%list.
Proof.
  intros Hsource Hvirtual_write.
  assert (Hwidth : Z.leb (width_bytes_Z w) Sail.xlen_bytes = true).
  { destruct w; reflexivity. }
  exists (tread ++ twrite)%list. split.
  - unfold Sail.execute_STORE.
    rewrite Hwidth. cbn [ST.Defs.assert_exp'].
    rewrite bind_return_defs. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hsource |].
    cbn beta iota zeta.
    rewrite <- app_nil_r.
    eapply sail_run_bind; [exact Hvirtual_write |].
    cbn beta iota zeta.
    constructor.
  - reflexivity.
Qed.

(* Expanded form: the generated default access-info computation is explicit,
   followed by the effective-address validation and [vmem_write_addr] wrapper. *)
Corollary sail_execute_store_from_access_info {S}
    (handle : effect_handler_on S)
    (imm : mword 12) (rs1 rs2 : ST.regidx) (w : AccessWidth)
    (source : mword 64) (stored : bool) state state1 state2
    tread tinfo tvirtual ai :
  sail_run handle (Sail.rX_bits rs2) state source state1 tread ->
  sail_run handle (Sail.default_access_info (ST.Store ST.Data))
    state1 ai state1 tinfo ->
  sail_run handle
    (Sail.vmem_write_explicit rs1 (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      (scalar_store_payload w source) (ST.Store ST.Data) ai false false false)
    state1 (Values.Ok stored) state2 tvirtual ->
  exists trace,
    sail_run handle
      (Sail.execute_STORE imm rs2 rs1 (width_bytes_Z w))
      state Sail.RETIRE_SUCCESS state2 trace /\
    trace = (tread ++ tinfo ++ tvirtual)%list.
Proof.
  intros Hsource Hinfo Hvirtual.
  assert (Hwrite : sail_run handle
      (Sail.vmem_write rs1 (Sail.sign_extend' 64 imm) (width_bytes_Z w)
        (scalar_store_payload w source) (ST.Store ST.Data) false false false)
      state1 (Values.Ok stored) state2 (tinfo ++ tvirtual)).
  { unfold Sail.vmem_write. eapply sail_run_bind; eassumption. }
  destruct (sail_execute_store_from_vmem_write handle imm rs1 rs2 w source stored
    state state1 state2 tread (tinfo ++ tvirtual) Hsource Hwrite)
    as [trace [Hrun Htrace]].
  exists trace. split; [exact Hrun |].
  rewrite Htrace. now rewrite app_assoc.
Qed.

Theorem sail_execute_store_fault_from_access_info {S}
    (handle : effect_handler_on S)
    (imm : mword 12) (rs1 rs2 : ST.regidx) (w : AccessWidth)
    (source : mword 64) outcome state state1 state2 tread tinfo tvirtual ai :
  sail_run handle (Sail.rX_bits rs2) state source state1 tread ->
  sail_run handle (Sail.default_access_info (ST.Store ST.Data)) state1 ai state1 tinfo ->
  sail_run handle
    (Sail.vmem_write_explicit rs1 (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      (scalar_store_payload w source) (ST.Store ST.Data) ai false false false)
    state1 (Values.Err outcome) state2 tvirtual ->
  sail_run handle (Sail.execute_STORE imm rs2 rs1 (width_bytes_Z w))
    state outcome state2 (tread ++ tinfo ++ tvirtual)%list.
Proof.
  intros Hsource Hinfo Hvirtual.
  assert (Hwidth : Z.leb (width_bytes_Z w) Sail.xlen_bytes = true) by (destruct w; reflexivity).
  unfold Sail.execute_STORE.
  rewrite Hwidth. cbn [ST.Defs.assert_exp'].
  rewrite bind_return_defs. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hsource |].
  cbn beta iota zeta. rewrite <- (app_nil_r tvirtual).
  rewrite app_assoc.
  eapply sail_run_bind with (tr1 := (tinfo ++ tvirtual)%list) (tr2 := []%list).
  - unfold Sail.vmem_write. eapply sail_run_bind; eassumption.
  - constructor.
Qed.

Theorem sail_execute_store_trap_from_virtual {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (imm : mword 12) (rs1 rs2 : ST.regidx) (w : AccessWidth) (source : mword 64)
    ai va priv ctx pc state state1 addressed final tread tinfo taddr tvirtual :
  sail_run handle (Sail.rX_bits rs2) state source state1 tread ->
  sail_run handle (Sail.default_access_info (ST.Store ST.Data)) state1 ai state1 tinfo ->
  sail_run handle (Sail.get_transformed_data_addr rs1 (Sail.sign_extend' 64 imm)
      (ST.Store ST.Data) ai (width_bytes_Z w))
    state1 (ST.Ext_DataAddr_OK va) addressed taddr ->
  sail_run handle (Sail.vmem_write_addr va (width_bytes_Z w) (scalar_store_payload w source)
      (ST.Store ST.Data) ai false false false)
    addressed (Values.Err (ST.Trap (priv, ctx, pc))) final tvirtual ->
  exists reported,
    sail_run handle (Sail.execute_STORE imm rs2 rs1 (width_bytes_Z w)) state
      (ST.Trap (priv, reported, pc)) final (tread ++ tinfo ++ taddr ++ tvirtual)%list /\
    sail_exception_outcome reported = sail_exception_outcome ctx /\
    ST.Trap (priv, reported, pc) = Sail.with_excinst_offset (ST.Trap (priv, ctx, pc)) va.
Proof.
  intros Hsource Hinfo Haddr Hfault.
  pose proof (sail_vmem_write_explicit_fault handle no_extra rs1 (Sail.sign_extend' 64 imm)
    (width_bytes_Z w) ai va (scalar_store_payload w source) _ state1 addressed final
    taddr tvirtual Haddr Hfault) as Hexplicit.
  pose proof (sail_execute_store_fault_from_access_info handle imm rs1 rs2 w source _
    state state1 final tread tinfo (taddr ++ tvirtual)%list ai Hsource Hinfo Hexplicit) as Hexec.
  cbn [Sail.with_excinst_offset] in Hexec.
  eexists. split; [exact Hexec | split].
  - destruct ctx; reflexivity.
  - reflexivity.
Qed.
