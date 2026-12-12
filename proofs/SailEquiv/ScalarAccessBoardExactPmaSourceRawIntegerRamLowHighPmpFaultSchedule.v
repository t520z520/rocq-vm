(** * Source replay for an integer store whose low fragment writes RAM before high PMP denial *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull
  MacroSchedule SeqMacroOutcome SailMacroOutcome ICacheBoundary BoundaryOutcomeAgreement ScalarAccessGeometry MemComposition
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmpFaultReplay.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_integer_ram_low_high_pmp_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic w first pa_low mid_tlb pa_high final_tlb fault walk_low walk_high,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    let rs := bv_extract 15 5 raw in
    let src := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    raw = encode_store w imm rs src /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    let ram_after := mem_write_bytes (sys_ram sys) pa_low
      (firstn (Z.to_nat first) (word_to_le_bytes w (read_xreg h src))) in
    is_aligned va w = false /\
    translation_active cs eff = true /\
    0 < first < width_bytes_Z w /\
    first = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w) /\
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low (Z.to_nat first) pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low (Z.to_nat first) = true /\
    translate_addr_direct cfg cs mid_tlb priv AccStore (@add_vec_int 64 va first) walk_high (TransOk pa_high final_tlb) /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high
      (Z.to_nat (width_bytes_Z w - first)) = true /\
    scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa_high (Z.to_nat (width_bytes_Z w - first)) pma_ram_attrs)
      = Some fault /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high ram_after ram_after /\
    (icache_byte_matches_ram (sys_ram sys) ic -> icache_byte_matches_ram ram_after ic).

Definition scalar_exact_board_source_raw_integer_ram_low_high_pmp_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_ram_low_high_pmp_fault_case sys h.

Theorem scalar_exact_board_source_raw_integer_ram_low_high_pmp_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_ram_low_high_pmp_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick Hcase Hrun.
  destruct Hmachine as [(Hreach & Hcoherent & Hboundary) HpmmM].
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase
    as (Hwait & Hnone & raw & fetch_txns & tlb & ic & w
      & first & pa_low & mid_tlb & pa_high & final_tlb & fault & walk_low & walk_high
      & Hfetch & Hbus & Hopcode & Hmisaligned & Hactive & Hfirst & Hsplit
      & Hlow & Hallow & Hrange & Hhigh & Hrange_high & Hdeny & Hwalk_low & Hwalk_high & Hpreserve).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & Hfetch_ok & Hmatch).
  set (rs := bv_extract 15 5 raw) in *.
  set (src := bv_extract 20 5 raw) in *.
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  assert (Hwidth_range : 1 <= width_bytes_Z w <= 8).
  { destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  pose proof (sail_scalar_page_split va _ Hwidth_range) as Hsail_split.
  rewrite <- Hsplit in Hsail_split.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs priv AccStore) in *.
  set (value := read_xreg h src).
  set (low_bytes := firstn (Z.to_nat first) (word_to_le_bytes w value)).
  set (ram_after := mem_write_bytes (sys_ram sys) pa_low low_bytes).
  assert (Hencoded :
    scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
      (sys_rom sys) (sys_ram sys) fetch_txns
      (FetchOk 4 (encode_store w imm rs src) (decode32 (encode_store w imm rs src)) tlb ic)
      (ST.F_Base (encode_store w imm rs src)) tlb fetched t_fetch).
  { now rewrite <- Hopcode. }
  destruct (scalar_exact_board_two_fragment_store_high_pmp_fault_from_fetch_with_controls
    sys h s (input_step_no i) w imm rs src tlb ic pa_low mid_tlb pa_high fault final_tlb
    first fetch_txns walk_low walk_high fetched t_fetch
    Hboundary Hwait Hnone Hfetch_ok Hencoded Hpaging Hsatp Hstatus Hpmp
    (Hpmm eff (fun _ => HpmmM)) Hmisaligned Hfirst Hsail_split Hactive Hlow Hhigh
    Hwalk_low Hwalk_high Hallow Hrange Hrange_high Hdeny Hepc Hsd (fun _ => Hgva)
    (Hvec (exception_code ExcStoreAccessFault)))
    as (paired_final & paired_trace & _ & Hlabel & Hpaired & Hobserves & Hclock & Hexact & Hcontrols & _).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hpaired)
    as (Hwaiting & Hfinal & Hmem & Htrace).
  subst waiting final trace.
  set (target := scalar_fault_address (@add_vec_int 64 va first) pa_high fault).
  set (trapped := apply_trap (set_icache (set_tlb h final_tlb) ic) false
    (exception_code ExcStoreAccessFault) target).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram_after)).
  set (data_trace := walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) ++ walk_high).
  exists sys_final, trapped, (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) target)
    (fetch_txns ++ data_trace)).
  split; [exact Hmem|].
  destruct Hclock as [[Hpath _ _] _].
  split.
  - split.
    + split.
      * eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * split; [|exact Hexact].
        change (icache_byte_matches_ram ram_after (hart_icache trapped)).
        assert (Hic : hart_icache trapped = ic).
        { unfold trapped, apply_trap.
          match goal with
          | |- context [take_trap ?csr ?mode ?pc ?irq ?code ?addr] =>
              destruct (take_trap csr mode pc irq code addr) as [[trap_mode trap_pc] trap_csr]
          end.
          reflexivity. }
        rewrite Hic. apply Hpreserve.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hfetch Hbus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s paired_final Hcontrols HpmmM).
  - split.
    + split; [left; exact Hlabel|exact Hpath].
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_integer_ram_low_high_pmp_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_ram_low_high_pmp_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_ram_low_high_pmp_fault_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.

