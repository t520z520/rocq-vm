(** * Source replay for a base FP load with a high physical fault *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailRun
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
  ScalarAccessBoardExactPmaFpSplitLoadHighPmpFault
  MacroSchedule SailMacroOutcome ScalarAccessBoardExactPmaRawFpLoadVirtualFault
  ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaFetchCoherence
  ICacheBoundary
  ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessRawFpMemoryEncoding ScalarAccessGeometry ScalarAccessFpLoadExecution.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_fp_split_load_high_physical_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw fetch_txns tlb ic fmt first pa_low mid_tlb pa_high final_tlb (pmp_fault : option paddr) walk_low walk_high,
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
    translation_active cs eff = true /\
    0 < first < width_bytes_Z w /\
    first = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w) /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_low (Z.to_nat first) pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low (Z.to_nat first) = true /\
    translate_addr_direct cfg cs mid_tlb priv AccLoad (@add_vec_int 64 va first) walk_high (TransOk pa_high final_tlb) /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys) /\
    match pmp_fault with
    | Some fault =>
        sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high
          (Z.to_nat (width_bytes_Z w - first)) = true /\
        scalar_first_denied
          (scalar_physical_checks cs eff AccLoad pa_high (Z.to_nat (width_bytes_Z w - first)) pma_ram_attrs) = Some fault
    | None => pma_check_range cfg pa_high (width_bytes_Z w - first) AccLoad false false = None
    end.

Definition scalar_exact_board_source_raw_fp_split_load_high_physical_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_fp_split_load_high_physical_fault_case sys h.

Theorem scalar_exact_board_source_raw_fp_split_load_high_physical_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_split_load_high_physical_fault_case sys h ->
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
      & first & pa_low & mid_tlb & pa_high & final_tlb & pmp_fault & walk_low & walk_high
      & Hfetch & Hbus & Hopcode & Hwidth & Hactive & Hfirst & Hsplit
      & Hlow & Hallow & Hrange & Hhigh & Hwalk_low & Hwalk_high & Hdenial).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  set (rs := bv_extract 15 5 raw) in *.
  set (imm := bv_extract 20 12 raw) in *.
  set (w := scalar_fp_access_width fmt) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  assert (Hwidth_range : 1 <= width_bytes_Z w <= 8).
  { destruct fmt; cbv [w scalar_fp_access_width width_bytes_Z width_bytes]; lia. }
  pose proof (sail_scalar_page_split va _ Hwidth_range) as Hsail_split.
  rewrite <- Hsplit in Hsail_split.
  set (va_high := @add_vec_int 64 va first).
  set (target := match pmp_fault with
                 | Some fault => scalar_fault_address va_high pa_high fault
                 | None => va_high
                 end).
  destruct (@scalar_exact_board_raw_fp_load_from_virtual_fault SailFloatOps
    sys h s (input_step_no i) raw fmt ExcLoadAccessFault target
    (fun data_txns => exists reads_low reads_high,
      data_txns = (walk_low ++ reads_low) ++ (walk_high ++ reads_high))
    tlb ic fetch_txns fetched t_fetch waiting final final_mem trace
    Hopcode Hwidth Hfs Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp
    (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccLoad) (fun _ => HpmmM))
    ltac:(intros entry postfetch ai Hhart Hcache Hcontrols;
      destruct (scalar_exact_board_fp_split_load_high_physical_fault_from_walks
        postfetch entry (sys_rom sys) (sys_ram sys) fmt va pa_low pa_high pmp_fault
        first walk_low walk_high mid_tlb final_tlb Hhart Hcache Hpaging Hsatp Hcontrols Hpmp
        Hfirst Hsail_split Hactive Hlow Hwalk_low Hallow Hrange Hhigh Hwalk_high Hdenial)
        as (high & reads_low & reads_high & data_trace & Hload & Hdata_bus & Hsafe
            & Hhigh_hart & Hhigh_cache & Hframe & Hvirtual);
      exists high, final_tlb, (ST.E_Load_Access_Fault tt),
        ((walk_low ++ reads_low) ++ (walk_high ++ reads_high)), data_trace;
      cbn zeta;
      split; [now exists reads_low, reads_high|];
      split; [constructor|];
      exact (conj Hload (conj Hdata_bus (conj Hsafe
        (conj Hhigh_hart (conj Hhigh_cache (conj Hframe Hvirtual)))))))
    Hepc Hsd (fun _ => conj (fun _ => Hgva) (Hvec (exception_code ExcLoadAccessFault))) Hfixed)
    as (trapped & data_txns & Hobserved & _ & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
  set (obs := mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) target) (fetch_txns ++ data_txns)).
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
        rewrite Hic.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hfetch Hbus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split.
      * left. exact Hlabel.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_fp_split_load_high_physical_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_split_load_high_physical_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_split_load_high_physical_fault_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
