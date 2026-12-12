(** * Observed compressed FP-load high-fragment physical-fault matcher *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpEnabledDecode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunBindInversion SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  ClockBridge HartStateEquiv MachineRegisterEquiv IrqEquivUpdateFull JumpAlignment ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaObservedCompressedTrapFetchFocused
  ScalarAccessBoardExactPmaObservedRvcFpSplitLoadHighPmpTrap
  ScalarAccessBoardExactPmaObservedRvcFpSplitLoadHighPmaTrap
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchMatch
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ICacheBoundary ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardControls
  SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.

Local Definition rvc_load_trap_board := sail_rva20s64_board_config 0x80000000.
Local Definition rvc_load_trap_cfg := board_to_platform_cfg rvc_load_trap_board 0.
Local Definition rvc_load_trap_handle := sail_scalar_physical_effects rvc_load_trap_board.
Local Definition rvc_load_trap_bus :=
  ram_bus_step (vb_ram_base rvc_load_trap_board) (vb_ram_size rvc_load_trap_board).
Local Definition rvc_load_trap_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Lemma rvc_load_trap_use_fixed_clock i s b waiting final final_mem trace :
  input_exit_wait i = false ->
  macro_ticks_once i ->
  sail_macro_step rvc_load_trap_handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s b waiting final final_mem trace ->
  sail_macro_step rvc_load_trap_handle (input_step_no i) false (fun _ => true)
    s b waiting final final_mem trace.
Proof.
  intros Hexit Htick Hrun. rewrite Hexit in Hrun.
  unfold sail_macro_step, sail_macro_program in *.
  apply sail_run_bind_decompose in Hrun.
  destruct Hrun as (result & middle & before & after & Hmain & Hclock & ->).
  eapply sail_run_bind; [exact Hmain|]. now rewrite Htick in Hclock.
Qed.

(** The callback gives the compressed decode and faulting translation after the
    concrete served fetch is known. *)
Definition scalar_exact_board_observed_rvc_fp_split_load_high_physical_trap_input
    i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  forall waiting final final_mem trace,
    sail_macro_step rvc_load_trap_handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc cause target,
      sail_macro_observes_hart_outcome rvc_load_trap_handle (input_step_no i)
        (input_exit_wait i) s mem waiting trace (HTrap false cause target) /\
      sail_macro_observation rvc_load_trap_handle (input_step_no i) (input_exit_wait i)
        initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = true /\
      forall half, ST.instr_info_instbits info = bv_zero_extend 32 half ->
      forall sys h tlb ic txns fetched t_fetch,
        R_scalar_exact_board_boundary 0x80000000 sys h s ->
        mem = rvc_load_trap_memory sys ->
          scalar_exact_board_fetch_match_witness h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) txns
          (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        exists rs rd (imm : bv 12) first walk_low pa_low mid_tlb walk_high pa_high final_tlb,
          decode16 half = Some (I_FLoad Fp64 rd rs (sext64 imm)) /\
          let w := scalar_fp_access_width Fp64 in
          let va := bv_add (read_xreg h rs) (sext64 imm) in
          let cs := hart_csr h in
          let priv := hart_priv h in
          let eff := effective_priv cs priv AccLoad in
          let va_high := @add_vec_int 64 va first in
          0 < first < width_bytes_Z w /\
          @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
            ST.returnM (first, width_bytes_Z w - first) /\
          translation_active cs eff = true /\
          translate_addr_direct rvc_load_trap_cfg cs tlb priv AccLoad va walk_low
            (TransOk pa_low mid_tlb) /\
          bus_txns_step rvc_load_trap_bus walk_low (sys_ram sys) (sys_ram sys) /\
          scalar_first_denied
            (scalar_physical_checks cs eff AccLoad pa_low (Z.to_nat first) pma_ram_attrs) = None /\
          sail_physical_byte_range (vb_ram_base rvc_load_trap_board)
            (vb_ram_size rvc_load_trap_board) pa_low (Z.to_nat first) = true /\
          translate_addr_direct rvc_load_trap_cfg cs mid_tlb priv AccLoad va_high walk_high
            (TransOk pa_high final_tlb) /\
          bus_txns_step rvc_load_trap_bus walk_high (sys_ram sys) (sys_ram sys) /\
          (pma_check_range rvc_load_trap_cfg pa_high (width_bytes_Z w - first)
             AccLoad false false = None \/
           sail_physical_byte_range (vb_ram_base rvc_load_trap_board)
             (vb_ram_size rvc_load_trap_board) pa_high
             (Z.to_nat (width_bytes_Z w - first)) = true /\
           exists fault, scalar_first_denied
             (scalar_physical_checks cs eff AccLoad pa_high
               (Z.to_nat (width_bytes_Z w - first)) pma_ram_attrs) = Some fault).


Theorem scalar_exact_board_observed_rvc_fp_split_load_high_physical_trap_matcher
    initial_ram disk sectors :
  @scalar_exact_board_ram_outcome_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_rvc_fp_split_load_high_physical_trap_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant HpmmM
    (Hexit & Htick & Hfs & Hadmit) Hrun.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  destruct (Hadmit waiting final final_mem trace Hrun)
    as (info & fault_priv & context & fault_pc & cause & target & Hobserved & Htyped
      & Hcompressed & Hroute).
  pose proof (rvc_load_trap_use_fixed_clock
    i s (rvc_load_trap_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite Hexit in Htyped, Hobserved.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches_focused
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace cause target
    (ST.Trap (fault_priv, context, fault_pc)) info Hinvariant Hfixed Hobserved
    Htyped Hcompressed)
    as (Hwait & half & txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & Hsafe).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s
    (input_step_no i) waiting final final_mem trace cause target Hboundary Hwait Hfixed Hobserved)
    as Hnone.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & _ & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct (Hroute half Hbits sys h tlb ic txns fetched t_fetch Hboundary eq_refl Hmatch)
    as (rs & rd & imm & first & walk_low & pa_low & mid_tlb & walk_high & pa_high & final_tlb
      & Hdecode16 & Hbounds & Hsplit & Hpaged
      & Hsource_low & Hwalk_low & Hallow_low & Hrange_low & Hsource_high & Hwalk_high & Hfault).
  destruct (scalar_exact_board_fetched_rvc_fp_load_decode sys h s _ _ tlb fetched t_fetch
    half rd rs imm Hboundary Hmatch Hfs Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  assert (Hround : exists trapped reads_low reads_high,
    let sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys)) in
    @hart_labeled_macro_step SailFloatOps RamState translate_addr_direct rvc_load_trap_cfg
      (derive_irqs rvc_load_trap_board sys 0) (clint_mtime (sys_clint sys)) rvc_load_trap_bus
      h (sys_ram sys) (mkHartMacroObservation (HTrap false cause target)
        (txns ++ ((walk_low ++ reads_low) ++ (walk_high ++ reads_high)))) trapped (sys_ram sys) /\
    waiting = false /\ final_mem = rvc_load_trap_memory sys /\
    @scalar_board_clocked_macro_execution SailFloatOps rvc_load_trap_board (input_step_no i) sys h s
      sys_final trapped final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final trapped final /\
    scalar_board_controls_preserved s final /\ hart_icache trapped = ic).
  { pose proof (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccLoad) (fun _ => HpmmM)) as Hmask.
    destruct Hfault as [Hdeny | (Hrange & fault & Hdeny)].
    - destruct (@scalar_exact_board_observed_rvc_fp_split_load_high_pma_trap SailFloatOps
        sys h s (input_step_no i) half Fp64 rs rd imm compressed first
        walk_low pa_low mid_tlb walk_high pa_high final_tlb tlb ic txns fetched t_fetch
        waiting final final_mem trace cause target
        Hdecode16 HC Hdecode Hexecute Hfs Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp Hmask
        Hbounds Hsplit Hpaged Hsource_low Hwalk_low Hallow_low Hrange_low Hsource_high Hwalk_high
        Hdeny Hepc Hsd (fun exc' _ => conj (fun _ => Hgva) (Hvec (exception_code exc'))) Hfixed Hobserved)
        as (trapped & reads_low & reads_high & _ & _ & Hround).
      exists trapped, reads_low, reads_high. exact Hround.
    - destruct (@scalar_exact_board_observed_rvc_fp_split_load_high_pmp_trap SailFloatOps
        sys h s (input_step_no i) half Fp64 rs rd imm compressed first
        walk_low pa_low mid_tlb walk_high pa_high final_tlb fault tlb ic txns fetched t_fetch
        waiting final final_mem trace cause target
        Hdecode16 HC Hdecode Hexecute Hfs Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp Hmask
        Hbounds Hsplit Hpaged Hsource_low Hwalk_low Hallow_low Hrange_low Hsource_high Hwalk_high
        Hrange Hdeny Hepc Hsd (fun exc' _ => conj (fun _ => Hgva) (Hvec (exception_code exc'))) Hfixed Hobserved)
        as (trapped & reads_low & reads_high & _ & _ & Hround).
      exists trapped, reads_low, reads_high. exact Hround. }
  destruct Hround as (trapped & reads_low & reads_high & Hlabel & Hwaiting & Hmem & Hclocked
    & Hexact & Hcontrols & Hic).
  exists (scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))), trapped,
    (mkHartMacroObservation (HTrap false cause target)
      (txns ++ ((walk_low ++ reads_low) ++ (walk_high ++ reads_high)))).
  split; [exact Hmem|]. constructor.
  - exact Hlabel.
  - rewrite Hexit. exact Hobserved.
  - exact Hclocked.
  - split.
    + destruct Hclocked as [[Hpath _ _] _].
      eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
    + split; [|exact Hexact].
      destruct Hmatch as (Hsource_fetch & Hbus_fetch & _).
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
      rewrite Hic.
      exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
        (sys_ram sys) txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys)
        ltac:(lia) Hcoherent Hsource_fetch Hbus_fetch)).
  - exact Hcontrols.
Qed.
