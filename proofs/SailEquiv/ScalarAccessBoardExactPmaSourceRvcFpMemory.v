(** * Source-labelled replay for compressed floating-point memory instructions *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Decode Hart.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessRvcFpDisabledDecode ScalarAccessRvcFpQuadrantZeroLoadDecode
  ScalarAccessRvcFpDoublewordMemoryDecode ScalarAccessRvcFpDoublewordStoreDecode
  ScalarAccessRvcFpQuadrantZeroStoreDecode ScalarAccessRvcStackDoublewordMemoryDecode
  ScalarAccessBoardExactPmaObservedSingleRangeRvcFpStore.

From RocqVM.Base Require Import Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SailBridge SailPhysicalBus
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaSourceRvcFpLoad ScalarAccessBoardExactPmaSourceRvcFpMemoryDisabled
  ScalarAccessBoardExactPmaSourceRvcFpStore.

Open Scope Z_scope.

Lemma scalar_rvc_fp_decoded_memory_forms (half : word16) ins :
  decode16 half = Some ins -> is_fp_instr ins = true ->
  (exists rd rs (imm : bv 12), ins = I_FLoad Fp64 rd rs (sext64 imm)) \/
  (exists rs src (imm : bv 12), ins = I_FStore Fp64 rs src (sext64 imm)).
Proof.
  intros Hdecode Hfp.
  destruct (source_rvc_fp_memory_encoding _ _ Hdecode Hfp)
    as ([Hquadrant | Hquadrant] & [Hformat | Hformat]).
  - pose proof (ScalarAccessRvcFpQuadrantZeroLoadDecode.source_rvc_fld_decode
      half Hquadrant Hformat) as Hload.
    change (decode16 half = Some (I_FLoad Fp64 (rvc_reg (bv_extract 2 3 half))
      (rvc_reg (bv_extract 7 3 half)) (zext64 (rvc_fsd_source_offset half)))) in Hload.
    rewrite <- rvc_fsd_offset_sign_extended in Hload.
    rewrite Hdecode in Hload. injection Hload as ->.
    left. do 3 eexists. reflexivity.
  - pose proof (source_rvc_fsd_decode half Hquadrant Hformat) as Hstore.
    change (decode16 half = Some (I_FStore Fp64 (rvc_reg (bv_extract 7 3 half))
      (rvc_reg (bv_extract 2 3 half)) (zext64 (rvc_fsd_source_offset half)))) in Hstore.
    rewrite <- rvc_fsd_offset_sign_extended in Hstore.
    rewrite Hdecode in Hstore. injection Hstore as ->.
    right. do 3 eexists. reflexivity.
  - pose proof (source_rvc_fldsp_decode half Hquadrant Hformat) as Hload.
    rewrite Hdecode in Hload. injection Hload as ->.
    left. do 3 eexists. reflexivity.
  - pose proof (source_rvc_fsdsp_decode half Hquadrant Hformat) as Hstore.
    rewrite <- rvc_stack_doubleword_memory_sign_extended_offset in Hstore.
    rewrite Hdecode in Hstore. injection Hstore as ->.
    right. do 3 eexists. reflexivity.
Qed.


Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_rvc_fp_memory_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists half fetch_txns tlb ic ins,
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    decode16 half = Some ins /\ is_fp_instr ins = true /\
    (forall rs src (imm : bv 12),
      fp_enabled (hart_csr h) = true -> ins = I_FStore Fp64 rs src (sext64 imm) ->
      scalar_exact_board_source_rvc_fp_store_cache_preserved sys h tlb ic rs src imm).

Definition scalar_exact_board_source_rvc_fp_memory_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    scalar_exact_board_source_rvc_fp_memory_case sys h.

Theorem scalar_exact_board_source_rvc_fp_memory_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_memory_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hcase) Hrun.
  destruct (Hcase sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl)
    as (Hwait & Hnone & half & fetch_txns & tlb & ic & ins & Hfetch & Hbus & Hdecode & Hfp & Hcache).
  destruct (fp_enabled (hart_csr h)) eqn:Hfs.
  - destruct (scalar_rvc_fp_decoded_memory_forms half ins Hdecode Hfp)
      as [(rd & rs & imm & ->) | (rs & src & imm & ->)].
    + eapply scalar_exact_board_source_rvc_fp_load_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfs|].
      exists half, fetch_txns, tlb, ic, rs, rd, imm. exact (conj Hfetch (conj Hbus Hdecode)).
    + eapply scalar_exact_board_source_rvc_fp_store_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfs|].
      exists half, fetch_txns, tlb, ic, rs, src, imm.
      split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hdecode|].
      apply Hcache; [first [exact Hfs | reflexivity] | reflexivity].
  - eapply scalar_exact_board_source_rvc_fp_memory_disabled_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfs|].
    exists half, fetch_txns, tlb, ic, ins. exact (conj Hfetch (conj Hbus (conj Hdecode Hfp))).
Qed.
