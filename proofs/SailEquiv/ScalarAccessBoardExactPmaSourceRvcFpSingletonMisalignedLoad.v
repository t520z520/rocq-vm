(** * Source-driven dispatch for misaligned singleton FLD and FLDSP *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaBoundary
  SailPhysicalBus SailScalarPhysicalBus SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailRun SailBridge MacroSchedule ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaSourceRvcFpFirstTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpServedLoadSchedule
  ScalarAccessBoardExactPmaSourceRvcFpSingletonLoadPhysicalFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpTranslatedSingletonRomPmpLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpTranslatedMisalignedSigLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpBareMisalignedSigLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpTranslatedMisalignedClintLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpBareMisalignedClintLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpBareMisalignedPhysicalLoadFaultSchedule
  ScalarAccessBoardExactPmaBootRomReadPermissions
  ScalarAccessBoardExactPmaWord64SingletonLoadRoute
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessSourceTranslationTotal
  ICacheBoundary.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_rvc_fp_singleton_misaligned_load_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs rd (imm : bv 12),
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    decode16 half = Some (I_FLoad Fp64 rd rs (sext64 imm)) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    is_aligned va W8 = false /\
    scalar_virtual_ranges (translation_active (hart_csr h)
      (effective_priv (hart_csr h) (hart_priv h) AccLoad)) va W8 = [(va, width_bytes W8)].

Definition scalar_exact_board_source_rvc_fp_singleton_misaligned_load_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    scalar_exact_board_source_rvc_fp_singleton_misaligned_load_case sys h.

Theorem scalar_exact_board_source_rvc_fp_singleton_misaligned_load_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_singleton_misaligned_load_case sys h ->
  sail_macro_step (sail_scalar_physical_effects board) (input_step_no i)
    (input_exit_wait i) (input_tick i) s
    (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      (input_step_no i) (input_exit_wait i) s
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting trace
      (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick Hcase Hrun.
  destruct Hcase as
    (Hwait & Hnone & Hfp & half & fetch_txns & tlb & ic & rs & rd & imm &
     Hfetch & Hfetchbus & Hdecode & Halign & Hplan).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccLoad).
  change (is_aligned va W8 = false) in Halign.
  change (scalar_virtual_ranges (translation_active cs eff) va W8 = [(va, width_bytes W8)]) in Hplan.

  destruct (translation_active cs eff) eqn:Hactive.
  - destruct (scalar_sail_board_direct_translation_total 0x80000000 0 cs tlb priv
      AccLoad va (sys_ram sys) ltac:(split; [reflexivity | apply Z.le_refl]))
      as (walk & result & Hwalk & Hbus & _).
    destruct result as [pa final_tlb | exc].
    2: {
      eapply scalar_exact_board_source_rvc_fp_first_translation_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_rvc_fp_first_translation_fault_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|]. exists half, fetch_txns, tlb, ic, rs, rd, imm, exc, walk.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|]. split; [|exact (conj Hwalk Hbus)].
      left. change (scalar_virtual_ranges (translation_active cs eff) va W8 = [(va, width_bytes W8)]).
      now rewrite Hactive.
    }
    destruct (scalar_exact_board_word64_singleton_load_route cs eff pa)
      as [Hpma | [Hsig | [Hclint | [[from_rom [fault Hdenied]] | [from_rom Hread]]]]].
    + eapply scalar_exact_board_source_rvc_fp_singleton_load_physical_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_rvc_fp_singleton_load_physical_fault_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|]. exists half, fetch_txns, tlb, ic, rs, rd, imm, pa, final_tlb, None, walk.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|]. split; [exact Halign|]. split; [exact Hplan|]. split; [exact Hactive|].
      split; [exact Hwalk|]. exact (conj Hbus Hpma).
    + eapply scalar_exact_board_source_rvc_fp_translated_misaligned_sig_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_rvc_fp_translated_misaligned_sig_load_fault_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|]. exists half, fetch_txns, tlb, ic, rs, rd, imm, pa, walk, final_tlb.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|]. split; [exact Halign|]. split; [exact Hactive|].
      exact (conj Hwalk (conj Hbus Hsig)).
    + eapply scalar_exact_board_source_rvc_fp_translated_misaligned_clint_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_rvc_fp_translated_misaligned_clint_load_fault_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|]. exists half, fetch_txns, tlb, ic, rs, rd, imm, walk, pa, final_tlb.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|]. split; [exact Halign|]. split; [exact Hactive|]. split; [exact Hplan|].
      split; [exact Hwalk|]. exact (conj Hbus Hclint).
    + destruct from_rom.
      * eapply scalar_exact_board_source_rvc_fp_translated_singleton_rom_pmp_load_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_rvc_fp_translated_singleton_rom_pmp_load_fault_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|]. exists half, fetch_txns, tlb, ic, rs, rd, imm, pa, fault, final_tlb, walk.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|]. split; [exact Halign|]. split; [exact Hplan|]. split; [exact Hactive|].
        split; [exact Hwalk|].
        destruct Hdenied as [Hrange Hdenied].
        destruct (scalar_exact_board_boot_rom_read_permissions pa 8 Hrange)
          as (Hpma & _ & Hnowrap).
        exact (conj Hbus (conj Hpma (conj Hrange (conj Hnowrap Hdenied)))).
      * eapply scalar_exact_board_source_rvc_fp_singleton_load_physical_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_rvc_fp_singleton_load_physical_fault_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|]. exists half, fetch_txns, tlb, ic, rs, rd, imm, pa, final_tlb, (Some fault), walk.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|]. split; [exact Halign|]. split; [exact Hplan|]. split; [exact Hactive|].
        split; [exact Hwalk|]. exact (conj Hbus Hdenied).
    + eapply scalar_exact_board_source_rvc_fp_served_load_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_rvc_fp_served_load_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|]. exists half, fetch_txns, tlb, ic, rs, rd, imm.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|]. do 6 right. left. exists from_rom, pa, walk, final_tlb.
      exact (conj Hactive (conj Hplan (conj Hwalk (conj Hread Hbus)))).
  - destruct (scalar_exact_board_word64_singleton_load_route cs eff va)
      as [Hpma | [Hsig | [Hclint | [[from_rom [fault Hdenied]] | [from_rom Hread]]]]].
    + eapply scalar_exact_board_source_rvc_fp_bare_misaligned_physical_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_rvc_fp_bare_misaligned_physical_load_fault_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|]. exists half, fetch_txns, tlb, ic, rs, rd, imm.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|]. split; [exact Hactive|]. split; [exact Halign|]. now left.
    + eapply scalar_exact_board_source_rvc_fp_bare_misaligned_sig_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_rvc_fp_bare_misaligned_sig_load_fault_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|]. exists half, fetch_txns, tlb, ic, rs, rd, imm.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|]. exact (conj Halign (conj Hactive Hsig)).
    + eapply scalar_exact_board_source_rvc_fp_bare_misaligned_clint_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_rvc_fp_bare_misaligned_clint_load_fault_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|]. exists half, fetch_txns, tlb, ic, rs, rd, imm.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|]. exact (conj Halign (conj Hactive Hclint)).
    + eapply scalar_exact_board_source_rvc_fp_bare_misaligned_physical_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_rvc_fp_bare_misaligned_physical_load_fault_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|]. exists half, fetch_txns, tlb, ic, rs, rd, imm.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|]. split; [exact Hactive|]. split; [exact Halign|]. right. now exists from_rom, fault.
    + eapply scalar_exact_board_source_rvc_fp_served_load_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_rvc_fp_served_load_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|]. exists half, fetch_txns, tlb, ic, rs, rd, imm.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|]. do 5 right. left. exists from_rom. exact (conj Hactive Hread).
Qed.


Theorem scalar_exact_board_source_rvc_fp_singleton_misaligned_load_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_singleton_misaligned_load_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_rvc_fp_singleton_misaligned_load_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
