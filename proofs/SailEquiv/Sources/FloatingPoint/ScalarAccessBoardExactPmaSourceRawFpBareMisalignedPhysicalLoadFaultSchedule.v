(** * Source replay for base-encoded Bare misaligned FP physical load faults *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaBareMisalignedSigLoadFaultBody
  ScalarAccessBoardExactPmaBareMisalignedRomLoadFaultBodyWidth
  ScalarAccessPaging
  ScalarPagingProfilePreservation
  ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessBoardExactPmaCompressedBareSingletonLoadFaultFromActual
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmpFaultFromWalk
  ScalarAccessBoardExactPmaTranslationReflect
  HartStateEquiv
  ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailRun
  SailRunDeterminism
  SailMacro
  SailPhysicalBus
  SailScalarPhysicalBus
  ScalarAccessBoardExactPmaBoundary
  BoundaryOutcomeAgreement
  SeqMacroOutcome.

From RocqVM.ISA Require Import Decode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
Open Scope Z_scope.
Import ListNotations.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaTranslatedFpLoadAccessFaultRound
  MacroSchedule SailMacroOutcome
  ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule
  BoardMmioTrace
  ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaFetchCoherence
  ICacheBoundary
  ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessFpLoadExecution
  ScalarAccessRawFpMemoryEncoding.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_fp_bare_misaligned_physical_load_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw fetch_txns tlb ic fmt,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x07 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
    let rs := bv_extract 15 5 raw in
    let imm := bv_extract 20 12 raw in
    let w := scalar_fp_access_width fmt in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    translation_active cs eff = false /\
    is_aligned va w = false /\
    (pma_check_range cfg va (width_bytes_Z w) AccLoad false false = None \/
     exists from_rom fault, scalar_exact_board_memory_range_pmp_denied from_rom cs eff va (width_bytes w) fault).

Definition scalar_exact_board_source_raw_fp_bare_misaligned_physical_load_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_fp_bare_misaligned_physical_load_fault_case sys h.

Theorem scalar_exact_board_source_raw_fp_bare_misaligned_physical_load_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_bare_misaligned_physical_load_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros [(Hreach & Hcoherent & Hboundary) HpmmM] Hexit Htick Hcase Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase
    as (Hwait & Hnone & Hfs & raw & fetch_txns & tlb & ic & fmt
      & Hfetch & Hbus & Hopcode & Hwidth & Hbare & Halign & Hroute).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & Hsafe_fetch & Hmatch).
  set (rs := bv_extract 15 5 raw).
  set (imm := bv_extract 20 12 raw).
  set (w := scalar_fp_access_width fmt).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (postfetch := set_icache (set_tlb h tlb) ic).
  assert (Hcontinue : forall target,
    scalar_exact_board_translated_load_access_fault_body sys postfetch va target w tlb
      (fun _ _ => True) ->
    exists sys' h' obs,
      final_mem = board_memory sys' /\
      @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
      @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s (board_memory sys) waiting trace (macro_boundary_outcome obs)).
  { intros target Hbody.
    destruct (@scalar_exact_board_translated_fp_load_access_fault_from_fetch SailFloatOps
      sys h s (input_step_no i) raw fmt tlb ic tlb fetch_txns fetched t_fetch target _
      Hopcode Hwidth Hfs Hboundary Hwait Hnone Hsafe_fetch Hmatch Hpaging Hsatp Hstatus Hpmp
      (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccLoad) (fun _ => HpmmM))
      Hbody Hepc Hsd (fun _ => Hgva) (Hvec (exception_code ExcLoadAccessFault)))
      as (expected & expected_trace & data_txns & devices & _ & _ & Hlabel & Hcanonical
        & Hobserved & Hclocked & Hexact & Hcontrols).
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hcanonical)
      as (Hwaiting & Hendpoint & Hmem & Htrace).
    subst expected expected_trace.
    set (trapped := apply_trap postfetch false (exception_code ExcLoadAccessFault) target).
    set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
    set (obs := mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) target)
      (fetch_txns ++ data_txns)).
    exists sys_final, trapped, obs.
    split; [exact Hmem|].
    split.
    - split.
      + split.
        * destruct Hclocked as [[Hpath _ _] _].
          eapply rt_trans; [exact Hreach|].
          exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
        * split; [|exact Hexact].
          change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
          assert (Htrap_cache : hart_icache trapped = hart_icache postfetch).
          { unfold trapped, apply_trap.
            destruct (take_trap (hart_csr postfetch) (hart_priv postfetch) (hart_pc postfetch)
              false (exception_code ExcLoadAccessFault) target) as [[mode pc] csr].
            reflexivity. }
          rewrite Htrap_cache.
          exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
            (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
            Hcoherent Hfetch Hbus)).
      + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
    - split.
      + split.
        * right. now exists sys.
        * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
      + now rewrite Hexit, Hwaiting. }
  destruct Hroute as [Hpma | [from_rom [fault Hdenied]]].
  - set (target := va).
    assert (Hbody : scalar_exact_board_translated_load_access_fault_body sys postfetch va target w tlb
      (fun _ _ => True)).
    { intros entry Hhart Hcache Hhartid Hclint Hcontrols.
      pose proof (scalar_paging_registers_from_hart postfetch entry
        (effective_priv (hart_csr h) (hart_priv h) AccLoad) Hhart Hpaging Hsatp) as Hregisters.
      pose proof (scalar_exact_board_sv39_pma 0x80000000 entry Hcontrols) as Htable.
      destruct (scalar_exact_board_bare_single_fragment_load_pma_denied 0x80000000
        (hart_csr h) (hart_priv h) tlb entry (sys_rom sys) (sys_ram sys) va w
        ltac:(lia) Halign Hregisters Hbare Htable
        (R_hart_pmp _ _ Hhart) Hpmp Hpma)
        as (canonical & Hload & Hvirtual).
      exists entry, [], [], canonical. cbn zeta.
      split; [exact I|]. split; [exact Hvirtual|].
      split; [exact Hload|]. split; [constructor|]. split; [reflexivity|].
      replace (set_tlb postfetch tlb) with postfetch
        by (unfold postfetch; destruct h; reflexivity).
      split; [exact Hhart|]. split; [exact Hcache|]. intros r Hneq. reflexivity. }
    exact (Hcontinue target Hbody).
  - destruct from_rom.
    + set (target := fault).
      pose proof (scalar_exact_board_bare_misaligned_rom_load_fault_body_width
          postfetch sys va fault w Halign Hbare Hpaging Hsatp Hpmp Hdenied) as Hrom.
      assert (Hbody : scalar_exact_board_translated_load_access_fault_body sys postfetch va target w tlb
        (fun _ _ => True)).
      { intros entry Hhart Hcache Hhartid Hclint Hcontrols.
        destruct (Hrom entry Hhart Hcache Hhartid Hclint Hcontrols)
          as (translated & data & devices & canonical & Hmatches & Hvirtual & Hload
            & Hbusdata & Hmmio & Htranslated & Htlb & Hframe).
        exists translated, data, devices, canonical.
        split; [exact I|]. split; [exact Hvirtual|]. split; [exact Hload|].
        split; [exact Hbusdata|]. split; [exact Hmmio|]. split; [exact Htranslated|].
        split; [exact Htlb|exact Hframe]. }
      exact (Hcontinue target Hbody).
    + set (target := fault).
      assert (Hbody : scalar_exact_board_translated_load_access_fault_body sys postfetch va target w tlb
        (fun _ _ => True)).
      { intros entry Hhart Hcache Hhartid Hclint Hcontrols.
        pose proof (scalar_paging_registers_from_hart postfetch entry
          (effective_priv (hart_csr h) (hart_priv h) AccLoad) Hhart Hpaging Hsatp) as Hregisters.
        pose proof (scalar_exact_board_sv39_pma 0x80000000 entry Hcontrols) as Htable.
        pose proof (scalar_exact_board_sv39_htif 0x80000000 entry Hcontrols) as Hhtif.
        destruct (scalar_exact_board_bare_single_fragment_load_pmp_denied 0x80000000
          (hart_csr h) (hart_priv h) tlb entry (sys_rom sys) (sys_ram sys) va fault w
          ltac:(lia) Halign Hregisters Hbare Htable Hhtif
          (R_hart_pmp _ _ Hhart) Hpmp (proj1 Hdenied) (proj2 Hdenied))
          as (reads & prefix_len & canonical & Hload & Hbusdata & Hsafe & _ & _ & Hvirtual).
        pose proof (scalar_exact_boundary_single_hart 0x80000000 sys h s Hboundary) as Hsingle.
        pose proof (scalar_sail_board_ram_trace_routes 0x80000000 reads sys (sys_ram sys) Hsingle
          (scalar_successful_ram_transactions_routable board reads (sys_ram sys) (sys_ram sys) Hsafe Hbusdata)
          Hbusdata) as Hroute_data.
        assert (Hramid : scalar_source_board_ram sys (sys_ram sys) = sys)
          by (destruct sys; reflexivity).
        rewrite Hramid in Hroute_data.
        exists entry, reads, (board_mmio_trace board reads), canonical. cbn zeta.
        split; [exact I|]. split; [exact Hvirtual|].
        split; [exact Hload|]. split; [exact Hroute_data|]. split; [reflexivity|].
        replace (set_tlb postfetch tlb) with postfetch
          by (unfold postfetch; destruct h; reflexivity).
        split; [exact Hhart|]. split; [exact Hcache|]. intros r Hneq. reflexivity. }
      exact (Hcontinue target Hbody).
Qed.

Theorem scalar_exact_board_source_raw_fp_bare_misaligned_physical_load_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_bare_misaligned_physical_load_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_bare_misaligned_physical_load_fault_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
