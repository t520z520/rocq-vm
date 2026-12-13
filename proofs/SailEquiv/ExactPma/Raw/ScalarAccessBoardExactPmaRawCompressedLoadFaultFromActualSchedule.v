(** * Compute the compressed LOAD fault plan from the actual observation *)
From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Operators_mwords.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ScalarAccessRvcOrdinaryLoadDecode ScalarAccessRvcOrdinaryLoadDecodeInverse
  ScalarAccessBoardExactPmaCompressedLoadRamExecutionReflect
  ScalarAccessBoardExactPmaObservedCompressedTrapFetch
  ScalarAccessBoardExactPmaObservedCompressedSingletonLoadFaultFromActual
  ScalarAccessBoardExactPmaObservedCompressedSplitLoadFaultFromActual
  ScalarAccessBoardExactPmaRawCompressedSingletonLoadFaultFromActualSchedule
  ScalarAccessBoardExactPmaRawCompressedSplitLoadFaultFromActualSchedule
  ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessBoardExactPmaRawCompressedPagedLoadFaultFromActualSchedule
  ScalarAccessBoardExactPmaObservedCompressedBareSingletonLoadFaultFromActual
  ScalarAccessBoardExactPmaRawCompressedBareSingletonLoadFaultFromActualSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ObservedCompressedLoadFault.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_compressed_load_fault_ram_policy sys h (half : word16) tlb : Prop :=
  let cs := hart_csr h in
  if translation_active cs (effective_priv cs (hart_priv h) AccLoad)
  then scalar_exact_board_compressed_paged_load_fault_ram_policy sys h half tlb
  else scalar_exact_board_compressed_bare_load_fault_ram_policy sys h half.

Definition scalar_exact_board_observed_compressed_load_fault_ram_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists cause address execution info,
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause address) /\
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting (ST.Step_Execute (execution, info))) /\
      ST.instr_info_compressed info = true /\
      forall half fetch_txns tlb ic,
        ST.instr_info_instbits info = bv_zero_extend 32 half ->
        fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
        bus_txns_step bus fetch_txns (sys_ram sys) (sys_ram sys) ->
        scalar_exact_board_compressed_load_fault_ram_policy sys h half tlb.

Theorem scalar_exact_board_observed_compressed_load_fault_ram_is_framed i s mem :
  scalar_exact_board_observed_compressed_load_fault_ram_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit) sys h waiting final final_mem trace Hmem Hinvariant Hpmm Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (cause & address & execution & info & Hobserve & Htyped & Hcompressed & Hroute).
  subst mem.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  pose proof Hobserve as Hobserve_fixed.
  rewrite Hexit in Hobserve_fixed, Htyped.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    cause address execution info Hinvariant Hfixed Hobserve_fixed Htyped Hcompressed)
    as (_ & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & _).
  pose proof Hmatch as (Hfetch & Hbus & _).
  pose proof (Hroute half fetch_txns tlb ic Hbits Hfetch Hbus) as Hselected.
  assert (Hresult : exists exc target data_tlb data_txns,
    let htrap := apply_trap (set_icache (set_tlb h data_tlb) ic) false (exception_code exc) target in
    let sys' := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys)) in
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation (HTrap false cause address) (fetch_txns ++ data_txns)) htrap (sys_ram sys) /\
    final_mem = board_memory sys /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' htrap final /\
    boundary sys' htrap final /\
    scalar_board_controls_preserved s final).
  { unfold scalar_exact_board_compressed_load_fault_ram_policy in Hselected.
    cbn beta zeta in Hselected.
    destruct (translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccLoad)).
    - unfold scalar_exact_board_compressed_paged_load_fault_ram_policy in Hselected.
      cbn beta zeta in Hselected.
      destruct (scalar_compressed_load_split_start h
        (bv_add (read_xreg h (rvc_load_base (rvc_ordinary_load_encoding half)))
          (sext64 (rvc_load_offset (rvc_ordinary_load_encoding half))))
        (rvc_load_width (rvc_ordinary_load_encoding half))).
      + destruct Hselected as ((w_source & signed & rd & rs & imm & Hdecode) & first &
          Hgeometry & Hroute_low & Hroute_high).
        pose proof (rvc_ordinary_load_bits_from_source_decode half w_source signed rd rs imm Hdecode)
          as Hform.
        destruct (scalar_exact_board_split_compressed_load_observed_fault_reflects
          initial_ram disk sectors sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
          waiting final final_mem trace cause address first Hinvariant Hform Hmatch Hgeometry
          Hroute_low Hroute_high Hfixed Hobserve_fixed) as (exc & target & data_tlb & data_txns &
            _ & _ & _ & _ & _ & _ & Hsource & _ & Hmemory & Hclock & Hnext & Hcontrols).
        exists exc, target, data_tlb, data_txns.
        exact (conj Hsource (conj Hmemory (conj Hclock (conj Hnext Hcontrols)))).
      + destruct Hselected as ((w_source & signed & rd & rs & imm & Hdecode) & Hpaged &
          Hgeometry & Hfragment_route).
        pose proof (rvc_ordinary_load_bits_from_source_decode half w_source signed rd rs imm Hdecode)
          as Hform.
        destruct (scalar_exact_board_singleton_compressed_load_observed_fault_reflects
          initial_ram disk sectors sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
          waiting final final_mem trace cause address Hinvariant Hform Hmatch Hpaged Hgeometry
          Hfragment_route Hfixed Hobserve_fixed) as (exc & target & data_tlb & data_txns &
            _ & _ & _ & _ & _ & _ & Hsource & _ & Hmemory & Hclock & Hnext & Hcontrols).
        exists exc, target, data_tlb, data_txns.
        exact (conj Hsource (conj Hmemory (conj Hclock (conj Hnext Hcontrols)))).
    - destruct Hselected as ((w_source & signed & rd & rs & imm & Hdecode) & Hbare & Hfragment_route).
      pose proof (rvc_ordinary_load_bits_from_source_decode half w_source signed rd rs imm Hdecode)
        as Hform.
      destruct (scalar_exact_board_bare_compressed_load_observed_fault_reflects
        initial_ram disk sectors sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
        waiting final final_mem trace cause address Hinvariant Hform Hmatch Hbare
        (fun _ => Hpmm) Hfragment_route Hfixed Hobserve_fixed) as (exc & target & data_tlb & data_txns &
          _ & _ & _ & _ & _ & _ & Hsource & _ & Hmemory & Hclock & Hnext & Hcontrols).
      exists exc, target, data_tlb, data_txns.
      exact (conj Hsource (conj Hmemory (conj Hclock (conj Hnext Hcontrols)))). }
  destruct Hresult as (exc & target & data_tlb & data_txns & Hsource & Hmemory & Hclock & Hnext & Hcontrols).
  set (htrap := apply_trap (set_icache (set_tlb h data_tlb) ic) false (exception_code exc) target).
  set (sys' := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  exists sys', htrap, cause, address, (fetch_txns ++ data_txns). split; [exact Hmemory|].
  constructor; assumption.
Qed.

Theorem scalar_exact_board_observed_compressed_load_fault_ram_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_compressed_load_fault_ram_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  destruct (scalar_exact_board_observed_compressed_load_fault_ram_is_framed
    i s (board_memory sys) Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hpmm Hrun)
    as (sys' & h' & cause & address & txns & Hmem & Hround).
  exists sys', h', (mkHartMacroObservation (HTrap false cause address) txns).
  exact (conj Hmem Hround).
Qed.

Theorem scalar_exact_board_observed_compressed_load_fault_ram_admits_paged i s mem :
  scalar_exact_board_observed_compressed_paged_load_fault_ram_input initial_ram disk sectors i s mem ->
  scalar_exact_board_observed_compressed_load_fault_ram_input i s mem.
Proof.
  intros (Hexit & Htick & Hadmit). refine (conj Hexit (conj Htick _)).
  intros sys h waiting final final_mem trace Hmem Hinvariant Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (cause & address & execution & info & Hobserve & Htyped & Hcompressed & Hroute).
  exists cause, address, execution, info.
  refine (conj Hobserve (conj Htyped (conj Hcompressed _))).
  intros half fetch_txns tlb ic Hbits Hfetch Hbus.
  pose proof (Hroute half fetch_txns tlb ic Hbits Hfetch Hbus) as Hpolicy.
  unfold scalar_exact_board_compressed_load_fault_ram_policy. cbn beta zeta.
  destruct (translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccLoad))
    eqn:Hpaged; [exact Hpolicy|].
  exfalso.
  unfold scalar_exact_board_compressed_paged_load_fault_ram_policy in Hpolicy.
  cbn beta zeta in Hpolicy.
  destruct (scalar_compressed_load_split_start h
    (bv_add (read_xreg h (rvc_load_base (rvc_ordinary_load_encoding half)))
      (sext64 (rvc_load_offset (rvc_ordinary_load_encoding half))))
    (rvc_load_width (rvc_ordinary_load_encoding half))) eqn:Hsplit.
  - destruct (scalar_compressed_load_split_geometry h _ _ _ Hsplit) as (Hactive & _ & _).
    change (translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccLoad) = true) in Hactive.
    rewrite Hpaged in Hactive. discriminate.
  - destruct Hpolicy as (_ & Hactive & _).
    change (translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccLoad) = true) in Hactive.
    rewrite Hpaged in Hactive. discriminate.
Qed.

Theorem scalar_exact_board_observed_compressed_load_fault_ram_admits_bare i s mem :
  scalar_exact_board_observed_compressed_bare_load_fault_ram_input initial_ram disk sectors i s mem ->
  scalar_exact_board_observed_compressed_load_fault_ram_input i s mem.
Proof.
  intros (Hexit & Htick & Hadmit). refine (conj Hexit (conj Htick _)).
  intros sys h waiting final final_mem trace Hmem Hinvariant Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (cause & address & execution & info & Hobserve & Htyped & Hcompressed & Hroute).
  exists cause, address, execution, info.
  refine (conj Hobserve (conj Htyped (conj Hcompressed _))).
  intros half fetch_txns tlb ic Hbits Hfetch Hbus.
  pose proof (Hroute half fetch_txns tlb ic Hbits Hfetch Hbus) as Hpolicy.
  pose proof Hpolicy as (_ & Hbare & _).
  unfold scalar_exact_board_compressed_load_fault_ram_policy. cbn beta zeta.
  change (translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccLoad) = false) in Hbare.
  rewrite Hbare. exact Hpolicy.
Qed.

End ObservedCompressedLoadFault.
