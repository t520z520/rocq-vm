(** * Source replay for Bare misaligned integer loads rejected by CLINT. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions gmap.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull MacroSchedule
  SeqMacroOutcome SailMacroOutcome ICacheBoundary BoundaryOutcomeAgreement ScalarAccessGeometry
  MemComposition ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessPointerMask
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaBareMisalignedRomLoadFaultBodyWidth
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmpFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaBareMisalignedClintLoadFaultBody
  ScalarAccessBoardExactPmaBareW4MisalignedClintLoadFaultBody
  ScalarAccessBoardExactPmaBareW2MisalignedClintLoadFaultBody
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultRound.
Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_integer_bare_misaligned_clint_load_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists (raw : bv 32) fetch_txns tlb ic (w : AccessWidth) (signed : bool),
    let cs := hart_csr h in
    let eff := effective_priv cs (hart_priv h) AccLoad in
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    let rs := bv_extract 15 5 raw in
    let rd := bv_extract 7 5 raw in
    let imm := bv_extract 20 12 raw in
    raw = encode_load w signed imm rs rd /\
    (w = W8 -> signed = true) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    is_aligned va w = false /\
    translation_active cs eff = false /\
    scalar_clint_window va (width_bytes_Z w).

Definition scalar_exact_board_source_raw_integer_bare_misaligned_clint_load_fault_input
    `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h, mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    scalar_exact_board_source_raw_integer_bare_misaligned_clint_load_fault_case sys h.

Theorem scalar_exact_board_source_raw_integer_bare_misaligned_clint_load_fault_step
    `{FloatOps} initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_bare_misaligned_clint_load_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    scalar_exact_board_source_labelled_round sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick Hcase Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct Hmachine as [(Hreach & Hcoherent & Hboundary) Hpmm_machine].
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  destruct Hcase as (Hwait & Hnone & raw & fetch_txns & tlb & ic & w & signed
    & Hfetch & Hbus & Hopcode & Hwidth & Hmisaligned & Hbare & Hwindow).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys) Hboundary Hpaging Hsatp Hlegal
    Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & Hfetch_ok & Hmatching).
  set (rs := bv_extract 15 5 raw) in *.
  set (rd := bv_extract 7 5 raw) in *.
  set (imm := bv_extract 20 12 raw) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs priv AccLoad) in *.
  set (code := exception_code ExcLoadAccessFault).
  assert (Hencoded : scalar_exact_board_fetch_match h
    (sample_retirement_state (sail_mip_before_callback s)) (sys_rom sys) (sys_ram sys) fetch_txns
    (FetchOk 4 (encode_load w signed imm rs rd) (decode32 (encode_load w signed imm rs rd)) tlb ic)
    (ST.F_Base (encode_load w signed imm rs rd)) tlb fetched t_fetch).
  { pose proof Hmatching as Hmatching_encoded. rewrite Hopcode in Hmatching_encoded.
    exact Hmatching_encoded. }
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  set (h_read := set_icache (set_tlb h tlb) ic).
  assert (Hbody_exists : exists fault_va,
    scalar_exact_board_translated_load_access_fault_body sys h_read va fault_va w tlb
      (fun _ _ => True)).
  { destruct w.
    - exfalso. unfold is_aligned, width_bytes_Z, width_bytes in Hmisaligned.
      rewrite Z.mod_1_r in Hmisaligned. discriminate.
    - destruct (scalar_exact_board_bare_w2_misaligned_clint_load_fault_body
        h_read sys va Hmisaligned ltac:(change (scalar_clint_window va 2); exact Hwindow)
        Hbare Hpaging Hsatp Hlegal) as (fault2 & suffix2 & Hbody2).
      exists fault2.
      
      intros body Hhart Hcache Hhartid Hclint Hcontrols.
      destruct (Hbody2 body Hhart Hcache Hhartid Hclint Hcontrols)
        as (translated & data_trace & devices & tread & [_ Hrest]).
      exists translated, data_trace, devices, tread. split; [exact I|exact Hrest].
    - destruct (scalar_exact_board_bare_w4_misaligned_clint_load_fault_body
        h_read sys va Hmisaligned ltac:(change (scalar_clint_window va 4); exact Hwindow)
        Hbare Hpaging Hsatp Hlegal) as (fault4 & suffix4 & Hbody4).
      exists fault4.
      intros body Hhart Hcache Hhartid Hclint Hcontrols.
      destruct (Hbody4 body Hhart Hcache Hhartid Hclint Hcontrols)
        as (translated & data_trace & devices & tread & [_ Hrest]).
      exists translated, data_trace, devices, tread. split; [exact I|exact Hrest].
    - destruct (scalar_exact_board_bare_misaligned_clint_load_fault_body
        h_read sys va Hmisaligned ltac:(change (scalar_clint_window va 8); exact Hwindow)
        Hbare Hpaging Hsatp Hlegal) as (fault8 & suffix8 & Hbody8).
      exists fault8.
      intros body Hhart Hcache Hhartid Hclint Hcontrols.
      destruct (Hbody8 body Hhart Hcache Hhartid Hclint Hcontrols)
        as (translated & data_trace & devices & tread & [_ Hrest]).
      exists translated, data_trace, devices, tread. split; [exact I|exact Hrest]. }
  destruct Hbody_exists as (fault_va & Hbody).
  destruct (scalar_exact_board_translated_load_access_fault_from_fetch
    sys h s (input_step_no i) signed imm rs rd w tlb ic tlb fetch_txns fetched t_fetch
    fault_va _ Hwidth Hboundary Hwait Hnone Hfetch_ok Hencoded Hpaging Hsatp Hstatus
    Hlegal Heffective_pmm Hbody Hepc Hsd (fun _ => Hstatus_bits) (Hvec code))
    as (expected & expected_trace & data_trace & devices & Hdevices
      & Hprojection & Hsource & Hcanonical & Hobserved & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst waiting final trace.
  set (htrap := apply_trap (set_icache (set_tlb h tlb) ic) false code fault_va).
  set (sys' := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  assert (Hnext_boundary : scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' htrap expected).
  { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s expected Hcontrols Hpmm_machine)].
    split.
    - eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hsilent _ _] _].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hsilent).
    - split; [|exact Hnext].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
      assert (Hic : hart_icache htrap = ic).
      { unfold htrap, apply_trap.
        match goal with
        | |- context [take_trap ?csr ?mode ?pc ?irq ?code0 ?addr] =>
            destruct (take_trap csr mode pc irq code0 addr) as [[trap_mode trap_pc] trap_csr]
        end. reflexivity. }
      rewrite Hic.
      exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
        (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
        Hcoherent Hfetch Hbus)). }
  exists sys', htrap, (mkHartMacroObservation (HTrap false code fault_va)
    (fetch_txns ++ data_trace)).
  split; [exact Hmemory|]. split; [exact Hnext_boundary|].
  split.
  - split; [right; exists sys; exact Hsource|].
    destruct Hclock as [[Hsilent _ _] _]. exact Hsilent.
  - now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_integer_bare_misaligned_clint_load_fault_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_source_raw_integer_bare_misaligned_clint_load_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_integer_bare_misaligned_clint_load_fault_step;
    [exact Hmachine|exact Hexit|exact Htick| |exact Hrun].
  exact (Hadmit sys h eq_refl Hmachine).
Qed.
