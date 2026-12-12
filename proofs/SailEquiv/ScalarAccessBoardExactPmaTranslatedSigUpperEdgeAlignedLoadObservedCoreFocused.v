(** * Focused observed core for an ordinary aligned load at the upper SIG edge

This adapts the lower-edge ordinary observed core to ordinary base
instructions.  The observed macro is connected to the canonical source/Sail
fetch by the focused noncompressed trap-fetch bridge.
*)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailMacroOutcome SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus ClockBridge SailPostlude MacroSchedule
  SeqMacroOutcome BoundaryOutcomeAgreement IrqEquivUpdateFull ICacheBoundary
  ScalarAccessSourceBoardMacro BoardMmioTrace ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaFetchMatch
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardControls ScalarAccessPointerMask
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaTranslatedSigUpperEdgeAlignedLoadMatched
  ScalarAccessBoardExactPmaObservedNoncompressedTrapFetchFocused
  ScalarAccessRawLoadStoreDecodeInversion.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).

Local Definition upper_sig_fetch_invariant `{FloatOps}
    initial_ram disk sectors sys h s : Prop :=
  clos_refl_trans SysState
    (fun before after => exists event,
      sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys /\
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) /\
  R_scalar_exact_board_boundary 0x80000000 sys h s.

Local Definition upper_sig_machine_boundary `{FloatOps}
    initial_ram disk sectors sys h s : Prop :=
  upper_sig_fetch_invariant initial_ram disk sectors sys h s /\
  scalar_pmm_disabled s PrivM.

Local Lemma upper_sig_silent_steps_reachable `{FloatOps} sys sys' :
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' ->
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after) sys sys'.
Proof.
  induction 1 as [before after Hstep | before | before middle after _ IHleft _ IHright].
  - apply rt_step. now exists EvSilent.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

Definition scalar_exact_board_observed_noncompressed_translated_sig_upper_edge_aligned_load_pma_fault_core_input
    `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    upper_sig_machine_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = false /\
      forall raw, ST.instr_info_instbits info = raw ->
      exists signed (imm : bv 12) rs rd w,
        decode32 raw = Some (I_Load w signed rd rs (sext64 imm)) /\
        let cs := hart_csr h in
        let eff := effective_priv cs (hart_priv h) AccLoad in
        let va := bv_add (read_xreg h rs) (sext64 imm) in
        translation_active cs eff = true /\
        forall fetch_txns tlb ic fetched t_fetch,
          scalar_exact_board_fetch_match_witness h
            (sample_retirement_state (sail_mip_before_callback s))
            (sys_rom sys) (sys_ram sys) fetch_txns
            (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
          is_aligned va w = true /\
          exists tlb_data walk,
            translate_addr_direct cfg cs tlb (hart_priv h) AccLoad va walk
              (TransOk (Z_to_bv 64 0x0C000020) tlb_data) /\
            bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk
              (sys_ram sys) (sys_ram sys).

Theorem scalar_exact_board_observed_noncompressed_translated_sig_upper_edge_aligned_load_pma_fault_core_focused
    `{FloatOps} initial_ram disk sectors i s mem :
  scalar_exact_board_observed_noncompressed_translated_sig_upper_edge_aligned_load_pma_fault_core_input
    initial_ram disk sectors i s mem ->
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    upper_sig_machine_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists sys' h' obs fetch_txns walk va tlb_data ic,
      sys' = scalar_source_board_tick
        (scalar_source_board (apply_trap
          (set_icache (set_tlb h tlb_data) ic) false
          (exception_code ExcLoadAccessFault) va) sys (sys_ram sys)) /\
      h' = apply_trap (set_icache (set_tlb h tlb_data) ic) false
          (exception_code ExcLoadAccessFault) va /\
      final_mem = board_memory sys' /\
      clos_refl_trans SysState
        (fun before after => exists event, sys_step board before event after)
        (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys' /\
      icache_byte_matches_ram (sys_ram sys') (hart_icache h') /\
      R_scalar_exact_board_boundary 0x80000000 sys' h' final /\
      scalar_pmm_disabled final PrivM /\
      hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) bus h sys obs h' sys /\
      board_mmio_trace board (fetch_txns ++ walk) = [] /\
      obs = mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) va)
        (fetch_txns ++ walk) /\
      sail_macro_step handle (input_step_no i) false (fun _ => true)
        s mem false final mem trace /\
      sail_macro_observes_hart_outcome handle (input_step_no i) false s mem false trace
        (HTrap false (exception_code ExcLoadAccessFault) va) /\
      scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final.
Proof.
  intros Hinput sys h waiting final final_mem trace Hmem Hboundary Hrun.
  destruct Hinput as (Hexit & Htick & Hadmit).
  destruct Hboundary as [[Hreach [Hcoherent Hexact]] Hpmm_machine].
  destruct (Hadmit sys h waiting final final_mem trace Hmem
    (conj (conj Hreach (conj Hcoherent Hexact)) Hpmm_machine) Hrun)
    as (info & fault_priv & context & fault_pc & Htyped & Hcompressed & Hroute_admit).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped. subst mem.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
  set (trap := ST.ExceptionContext_trap context).
  set (cause := uint (Sail.exceptionType_bits_forwards trap)).
  set (address := Sail.tval (Sail.xtval_exception_value trap
    (ST.ExceptionContext_excinfo context))).
  assert (Hobserve : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) waiting trace (HTrap false cause address)).
  { unfold sail_macro_observes_hart_outcome. rewrite Hactive.
    eexists. split; [exact Htyped|reflexivity]. }
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  destruct (scalar_exact_board_reachable_observed_noncompressed_trap_fetch_matches_focused
      initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
      cause address (ST.Trap (fault_priv, context, fault_pc)) info
      (ST.instr_info_instbits info) (conj Hreach (conj Hcoherent Hexact)) Hrun Hobserve
      ltac:(now rewrite Hactive) Hcompressed eq_refl)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & Hfetch_ok).
  destruct (Hroute_admit (ST.instr_info_instbits info) eq_refl)
    as (signed & imm & rs & rd & w & Hdecode & Hactive_page & Htranslated).
  destruct (scalar_decode32_load_exact_immediate
    (ST.instr_info_instbits info) w signed rd rs imm Hdecode)
    as (Hsign & Hencoding).
  destruct (Htranslated fetch_txns tlb ic fetched t_fetch Hmatching)
    as (Haligned & tlb_data & walk & Htranslate & Hwalk).
  set (cs := hart_csr h).
  set (eff := effective_priv cs (hart_priv h) AccLoad).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (code := exception_code ExcLoadAccessFault).
  set (htrap := apply_trap (set_icache (set_tlb h tlb_data) ic) false code va).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace cause address Hexact Hwait Hrun Hobserve) as Hnone.
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  pose proof Hmatching as Hmatching_encoded. rewrite Hencoding in Hmatching_encoded.
  destruct (scalar_exact_board_translated_sig_upper_edge_aligned_load_fault_from_fetch
      sys h s (input_step_no i) signed imm rs rd w tlb ic tlb_data fetch_txns
      fetched t_fetch walk Hsign Hexact Hwait Hnone Hfetch_ok Hmatching_encoded
      Hpaging Hsatp Hstatus Hlegal Heffective_pmm Haligned Hactive_page Htranslate Hwalk Hepc Hsd
      (fun _ => Hstatus_bits) (Hvec code))
    as (expected & expected_trace & Hwalk_mmio & Hfetch_walk_mmio & Hsource & Hcanonical
      & Hobserved & Hclock & Hnext & Hcontrols & Hdet).
  destruct (Hdet waiting final final_mem trace Hrun)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst waiting final_mem expected expected_trace.
  pose proof (ScalarAccessBoardBoundaryComposition.scalar_macro_execution_schedule _ _ _ _ _ _ _ _
    (scalar_clocked_macro_execution _ _ _ _ _ _ _ _ Hclock)) as Hsilent_schedule.
  pose proof (upper_sig_silent_steps_reachable sys sys_final Hsilent_schedule) as Hsilent_reach.
  assert (Hnext_reach : clos_refl_trans SysState
      (fun before after => exists event, sys_step board before event after)
      (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys_final).
  { eapply rt_trans; eassumption. }
  pose proof Hmatching as (Hsource_fetch & Hfetch_bus & _ & _ & _ & _ & _).
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) fetch_txns 4 (ST.instr_info_instbits info)
    (decode32 (ST.instr_info_instbits info)) tlb ic (sys_ram sys)
    ltac:(lia) Hcoherent Hsource_fetch Hfetch_bus)) as Hcoherent_fetch.
  assert (Htrap_cache : forall hs irq trap_code tval,
      hart_icache (apply_trap hs irq trap_code tval) = hart_icache hs).
  { intros hs irq trap_code tval. unfold apply_trap.
    destruct (take_trap (hart_csr hs) (hart_priv hs) (hart_pc hs)
      irq trap_code tval) as [[trap_mode trap_pc] trap_csr]. reflexivity. }
  assert (Hnext_coherent : icache_byte_matches_ram (sys_ram sys_final) (hart_icache htrap)).
  { unfold sys_final. simpl. unfold htrap. rewrite Htrap_cache. exact Hcoherent_fetch. }
  assert (Hnext_pmm : scalar_pmm_disabled final PrivM).
  { unfold scalar_pmm_disabled in *.
    rewrite (Hcontrols (ST.R_bitvector_64 ST.mseccfg)
      ltac:(unfold scalar_board_control_registers; simpl; tauto)).
    exact Hpmm_machine. }
  exists sys_final, htrap, (mkHartMacroObservation (HTrap false code va) (fetch_txns ++ walk)),
    fetch_txns, walk, va, tlb_data, ic.
  unfold sys_final, htrap, code, va in *.
  split; [reflexivity|]. split; [reflexivity|].
  split.
  { unfold board_memory, scalar_source_board_tick, scalar_source_board.
    simpl. reflexivity. }
  split; [exact Hnext_reach|]. split; [exact Hnext_coherent|]. split; [exact Hnext|].
  split; [exact Hnext_pmm|]. split; [exact Hsource|]. split; [exact Hfetch_walk_mmio|].
  split; [reflexivity|]. split; [exact Hcanonical|]. split; [exact Hobserved|]. exact Hclock.
Qed.
