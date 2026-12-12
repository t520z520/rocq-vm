(** * Relate enabled compressed floating-point memory decoding to the source instruction *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Decode Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv RvcDecode
  MachineRegisterEquiv IrqEquivTimerProfile JumpAlignment ScalarAccessBoardMisaProfile
  ScalarAccessFpLoadDecode ScalarAccessFpLoadExecution ScalarAccessFpStoreExecution ScalarAccessRawFpMemoryEncoding
  ScalarAccessRvcFpDisabledDecode ScalarAccessRvcFpDoublewordMemoryDecode
  ScalarAccessRvcFpDoublewordStoreDecode ScalarAccessRvcFpQuadrantZeroStoreDecode
  ScalarAccessRvcFpQuadrantZeroLoadDecode
  ScalarAccessBoardExactPmaObservedSingleRangeRvcFpStore
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchMatch
  IrqEquivUpdateFull ClockBridge.

Open Scope Z_scope.

Lemma sail_rvc_fp_guards_from_profile fallback h s :
  R_hart h s ->
  fp_enabled (hart_csr h) = true ->
  ST.register_lookup sail_r_misa s = rva20s64_misa ->
  sail_misa_c_enabled s /\
  exists trace, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_Zcd) s true s trace.
Proof.
  intros Hhart Hfs Hmisa.
  destruct (scalar_board_misa_extension_bits s Hmisa)
    as (_ & _ & _ & HD & HF & _).
  assert (HC : sail_misa_c_enabled s).
  { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa s) = Z_to_bv 1 1).
    rewrite Hmisa. apply bv_eq. reflexivity. }
  split; [exact HC|]. apply sail_zcd_enabled_runs; [exact HC|].
  change (exists trace, sail_run (with_registers fallback)
    (Sail.float_load_store_width_supported (scalar_fp_mem_width Fp64)) s true s trace).
  apply (scalar_sail_fp_load_width_guard_runs fallback h s Fp64 Hhart Hfs HF).
  intros _. exact HD.
Qed.

Local Lemma rvc_fp_sext64_injective (x y : bv 12) :
  sext64 x = sext64 y -> x = y.
Proof.
  intro H. apply bv_eq_signed.
  pose proof (f_equal bv_signed H) as Hsigned.
  unfold sext64 in Hsigned.
  rewrite (bv_sign_extend_signed 64 x), (bv_sign_extend_signed 64 y) in Hsigned by lia.
  exact Hsigned.
Qed.

Theorem sail_decode_enabled_rvc_fp_store h fetched half rs src (imm : bv 12) :
  R_hart h fetched ->
  fp_enabled (hart_csr h) = true ->
  ST.register_lookup sail_r_misa fetched = rva20s64_misa ->
  decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) ->
  sail_misa_c_enabled fetched /\
  exists compressed,
    (exists trace, sail_run (with_registers reject_effects)
      (Sail.ext_decode_compressed half) fetched compressed fetched trace) /\
    Sail.execute compressed = ST.returnM (ST.ExecuteAs (scalar_sail_fp_store Fp64 imm rs src)).
Proof.
  intros Hhart Hfs Hmisa Hsource.
  destruct (sail_rvc_fp_guards_from_profile reject_effects h fetched Hhart Hfs Hmisa)
    as (HC & Hzcd).
  split; [exact HC|].
  destruct (source_rvc_fp_memory_encoding _ _ Hsource eq_refl) as (Hq & [Hfld | Hfsd]).
  - destruct Hq as [Hq | Hq].
    + pose proof (ScalarAccessRvcFpQuadrantZeroLoadDecode.source_rvc_fld_decode half Hq Hfld) as Hload.
      rewrite Hload in Hsource. discriminate.
    + pose proof (source_rvc_fldsp_decode half Hq Hfld) as Hload.
      rewrite Hload in Hsource. discriminate.
  - assert (Hstack : exists stack : bool,
        bv_extract 0 2 half = Z_to_bv 2 (if stack then 2 else 0)).
    { destruct Hq as [Hq | Hq]; [exists false|exists true]; exact Hq. }
    destruct Hstack as (stack & Hstack_q).
    destruct (rvc_fp_store_decode_execute_by_quadrant stack half fetched Hstack_q Hfsd)
      as (Hcanonical & Hdecode & Hexecute).
    rewrite Hcanonical in Hsource. injection Hsource as Hrs Hsrc Himm.
    assert (rvc_fp_store_base stack half = rs) as <- by exact Hrs.
    assert (rvc_fp_store_source stack half = src) as <- by exact Hsrc.
    assert (rvc_fp_store_immediate stack half = imm) as <-.
    { apply rvc_fp_sext64_injective, bv_eq. exact Himm. }
    eexists. split; [exact (Hdecode HC Hzcd)|exact Hexecute].
Qed.

Theorem sail_decode_enabled_rvc_fp_load h fetched half rd rs (imm : bv 12) :
  R_hart h fetched ->
  fp_enabled (hart_csr h) = true ->
  ST.register_lookup sail_r_misa fetched = rva20s64_misa ->
  decode16 half = Some (I_FLoad Fp64 rd rs (sext64 imm)) ->
  sail_misa_c_enabled fetched /\
  exists compressed,
    (exists trace, sail_run (with_registers reject_effects)
      (Sail.ext_decode_compressed half) fetched compressed fetched trace) /\
    Sail.execute compressed = ST.returnM (ST.ExecuteAs (scalar_sail_fp_load Fp64 imm rs rd)).
Proof.
  intros Hhart Hfs Hmisa Hsource.
  destruct (sail_rvc_fp_guards_from_profile reject_effects h fetched Hhart Hfs Hmisa)
    as (HC & Hzcd).
  split; [exact HC|].
  destruct (source_rvc_fp_memory_encoding _ _ Hsource eq_refl) as ([Hq | Hq] & [Hfld | Hfsd]).
  - pose proof (ScalarAccessRvcFpQuadrantZeroLoadDecode.source_rvc_fld_decode half Hq Hfld) as Hload.
    change (decode16 half = Some (I_FLoad Fp64 (rvc_reg (bv_extract 2 3 half))
      (rvc_reg (bv_extract 7 3 half)) (zext64 (rvc_fsd_source_offset half)))) in Hload.
    rewrite <- rvc_fsd_offset_sign_extended in Hload.
    rewrite Hload in Hsource. injection Hsource as Hrd Hrs Himm.
    assert (_ = imm) as <- by (apply rvc_fp_sext64_injective; first [exact Himm | apply bv_eq; exact Himm]).
    subst rd rs.
    exists (sail_rvc_fld_instruction half). split.
    + exact (sail_decode_rvc_fld_runs_with_guard reject_effects fetched half HC Hzcd Hq Hfld).
    + rewrite sail_rvc_fld_decode_executes_as, sail_rvc_fld_redirect_fp64.
      rewrite rvc_fsd_offset_concat. reflexivity.
  - rewrite (source_rvc_fsd_decode half Hq Hfsd) in Hsource. discriminate.
  - rewrite (source_rvc_fldsp_decode half Hq Hfld) in Hsource.
    injection Hsource as Hrd Hrs Himm.
    assert (_ = imm) as <- by (apply rvc_fp_sext64_injective; first [exact Himm | apply bv_eq; exact Himm]).
    subst rd rs.
    exists (sail_rvc_fldsp_instruction half). split.
    + exact (sail_decode_rvc_fldsp_runs_with_guard reject_effects fetched half HC Hzcd Hq Hfld).
    + rewrite sail_rvc_fldsp_execute_as, sail_rvc_fldsp_redirect_fp64. reflexivity.
  - rewrite (source_rvc_fsdsp_decode half Hq Hfsd) in Hsource. discriminate.
Qed.

Local Lemma scalar_exact_board_fetched_rvc_fp_profile
    sys h s txns result tlb fetched fetch_trace half :
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  scalar_exact_board_fetch_match_witness h (sample_retirement_state (sail_mip_before_callback s))
    (sys_rom sys) (sys_ram sys) txns result (ST.F_RVC half) tlb fetched fetch_trace ->
  R_hart (set_tlb h tlb) fetched /\
  ST.register_lookup sail_r_misa fetched = rva20s64_misa.
Proof.
  intros Hboundary (_ & _ & _ & _ & Hhart & _ & Hframe).
  split; [exact Hhart|].
  rewrite Hframe by discriminate.
  rewrite scalar_board_misa_at_retirement_sample.
  exact (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary).
Qed.

Theorem scalar_exact_board_fetched_rvc_fp_store_decode
    sys h s txns result tlb fetched fetch_trace half rs src (imm : bv 12) :
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  scalar_exact_board_fetch_match_witness h (sample_retirement_state (sail_mip_before_callback s))
    (sys_rom sys) (sys_ram sys) txns result (ST.F_RVC half) tlb fetched fetch_trace ->
  fp_enabled (hart_csr h) = true ->
  decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) ->
  sail_misa_c_enabled fetched /\
  exists compressed,
    (exists trace, sail_run (with_registers reject_effects)
      (Sail.ext_decode_compressed half) fetched compressed fetched trace) /\
    Sail.execute compressed = ST.returnM (ST.ExecuteAs (scalar_sail_fp_store Fp64 imm rs src)).
Proof.
  intros Hboundary Hfetch Hfs Hdecode.
  destruct (scalar_exact_board_fetched_rvc_fp_profile sys h s txns result tlb fetched fetch_trace
    half Hboundary Hfetch) as (Hhart & Hmisa).
  eapply sail_decode_enabled_rvc_fp_store; eassumption.
Qed.

Theorem scalar_exact_board_fetched_rvc_fp_load_decode
    sys h s txns result tlb fetched fetch_trace half rd rs (imm : bv 12) :
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  scalar_exact_board_fetch_match_witness h (sample_retirement_state (sail_mip_before_callback s))
    (sys_rom sys) (sys_ram sys) txns result (ST.F_RVC half) tlb fetched fetch_trace ->
  fp_enabled (hart_csr h) = true ->
  decode16 half = Some (I_FLoad Fp64 rd rs (sext64 imm)) ->
  sail_misa_c_enabled fetched /\
  exists compressed,
    (exists trace, sail_run (with_registers reject_effects)
      (Sail.ext_decode_compressed half) fetched compressed fetched trace) /\
    Sail.execute compressed = ST.returnM (ST.ExecuteAs (scalar_sail_fp_load Fp64 imm rs rd)).
Proof.
  intros Hboundary Hfetch Hfs Hdecode.
  destruct (scalar_exact_board_fetched_rvc_fp_profile sys h s txns result tlb fetched fetch_trace
    half Hboundary Hfetch) as (Hhart & Hmisa).
  eapply sail_decode_enabled_rvc_fp_load; eassumption.
Qed.
