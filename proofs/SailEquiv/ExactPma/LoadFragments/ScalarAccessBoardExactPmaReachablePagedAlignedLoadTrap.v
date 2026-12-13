(** * Close a reachable paged aligned LOAD trap from the served source fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MemComposition
  ScalarAccessPointerMask ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaEncodedLoadTrapInversion
  ScalarAccessBoardExactPmaObservedPagedAlignedLoadTrap
  ScalarAccessBoardExactPmaRamOutcomeAdapters ScalarAccessSourceGeometry ScalarAccessBoardExactPmaRamRoundInvariant
  ScalarAccessBoardTraceRegisterFrame ScalarAccessBoardControls ScalarAccessBoardExactPmaTrapControlFromBoundary
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessAlignedRange
  ScalarAccessBoardExactPmaObservedSingletonLoadTranslationTrap.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reachable_paged_aligned_load_trap_from_source_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no w (signed : bool) (imm : bv 12) rs rd
    tlb ic fetch_txns waiting final final_mem trace cause trap_address :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let handle := sail_scalar_physical_effects board in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let raw := encode_load w signed imm rs rd in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  hart_wait h = false ->
  (w = W8 -> signed = true) ->
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus fetch_txns ram ram ->
  is_aligned va w = true ->
  translation_active cs eff = true ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa (width_bytes_Z w) AccLoad false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  exists exc data_tlb data_txns trapped sys',
    cause = exception_code exc /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, width_bytes w)]
      data_txns (LoadFault exc trap_address data_tlb) /\
    hart_tlb trapped = data_tlb /\ hart_icache trapped = ic /\
    sys_ram sys' = ram /\ final_mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns)) trapped ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' trapped final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' trapped final /\
    (Forall (sail_event_preserves_register (ST.R_bitvector_64 ST.mseccfg)) trace ->
     scalar_board_controls_preserved s final).
Proof.
  intros board cfg bus handle rom ram mem raw cs priv eff va Hwait Hwidth Hinvariant
    Hfetch Hfetch_bus Haligned Hactive Hroute Hactual Hobserve.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Hmisalign_profile & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no waiting final
    final_mem trace cause trap_address Hboundary Hwait Hactual Hobserve) as Hnone.
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intro Hmachine. now rewrite Hmachine in Hactive. }
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule sys h s
    fetch_txns raw tlb ic ram Hboundary Hpaging Hsatp Hlegal Hcoherent Hmisalign_profile Hfetch Hfetch_bus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  destruct (scalar_exact_board_encoded_load_trap_has_virtual_error sys h s step_no w signed imm rs rd
    tlb ic fetch_txns fetched t_fetch waiting final final_mem trace cause trap_address
    Hboundary Hwait Hwidth Hmatch Hpaging Hsatp Hstatus Heffective_pmm Hactual Hobserve)
    as (fault_priv & context & fault_pc & executed & t_virtual & Hvirtual & Hlabel).
  assert (Hhandler : forall exc target,
    sail_exception_outcome context = HTrap false (exception_code exc) target ->
    let code := exception_code exc in
    let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)).
  { intros exc target _ code delegated vec. split.
    - intros _. exact Hstatus_bits.
    - exact (Hvec code). }
  destruct (scalar_exact_board_paged_aligned_load_trap_boundary_from_virtual
    sys h s step_no w signed imm rs rd tlb ic fetch_txns fetched t_fetch waiting final final_mem trace
    fault_priv context fault_pc executed t_virtual Hwidth Hboundary Hwait Hnone Hmatch Hpaging Hsatp
    Hstatus Hlegal Heffective_pmm Haligned Hactive Hroute Hepc Hsd Hhandler Hvirtual Hactual)
    as (exc & target & data_tlb & data_txns & translated & fault_context & t_fragment
      & Hfragment & Hexecuted & Hload & Hdata & Hlabel_load & _ & Hmem & Htlb & Hic
      & Hsource & _ & Hclock & Hboundary').
  assert (Houtcome : HTrap false cause trap_address = HTrap false (exception_code exc) target).
  { exact (eq_trans (eq_sym Hlabel) Hlabel_load). }
  assert (Hcause : cause = exception_code exc) by congruence.
  assert (Htarget : target = trap_address) by congruence.
  subst target.
  rewrite Hlabel in Hsource.
  set (trapped := apply_trap (set_icache (set_tlb h data_tlb) ic) false (exception_code exc) trap_address).
  set (sys' := scalar_source_board_tick (scalar_source_board trapped sys ram)).
  assert (Hram : sys_ram sys' = ram) by reflexivity.
  pose proof (scalar_exact_board_reachable_ram_round_invariant initial_ram disk sectors
    sys h s step_no sys' trapped final ram fetch_txns data_txns 4 raw (decode32 raw) tlb ic
    (HTrap false cause trap_address) Hinvariant Hfetch Hfetch_bus Hsource Hic Hram
    (fun _ Hcoherent => Hcoherent) Hclock Hboundary') as Hnext.
  exists exc, data_tlb, data_txns, trapped, sys'.
  split; [exact Hcause|]. split; [exact Hload|]. split; [exact Htlb|]. split; [exact Hic|].
  split; [exact Hram|]. split; [exact Hmem|].
  split; [exact Hsource|]. split; [exact Hclock|]. split; [exact Hnext|].
  intro Htrace_frame.
  exact (scalar_exact_board_ordinary_trap_controls_from_actual_trace 0x80000000
    sys h s step_no sys' final data_tlb ic false (exception_code exc) trap_address waiting final_mem trace
    Hboundary Hboundary' Hclock Hactual Htrace_frame).
Qed.
