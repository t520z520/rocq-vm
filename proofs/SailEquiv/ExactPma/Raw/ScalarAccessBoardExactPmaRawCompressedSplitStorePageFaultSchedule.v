(** * Replay either page fault of a served compressed STORE across a page boundary *)
From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Operators_mwords.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule ScalarAccessPointerMask
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ScalarAccessRvcOrdinaryStoreDecode ScalarAccessBoardExactPmaObservedCompressedSplitStoreHighTranslationTrap
  ScalarAccessBoardExactPmaObservedCompressedSplitStoreLowTranslationTrap
  ScalarAccessBoardExactPmaCompressedSplitStoreLowTranslationTrap
  ScalarAccessBoardExactPmaCompressedSplitStorePageFaultRoute
  ScalarAccessBoardExactPmaObservedCompressedTrapFetch
  ScalarAccessBoardExactPmaCompressedFetchResultUnique.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ObservedCompressedSplitStorePageFault.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_compressed_split_store_page_fault_policy
    sys h (half : word16) tlb (ic : ICacheState) address : Prop :=
  let encoding := rvc_ordinary_store_encoding half in
  let w := rvc_store_width encoding in
  let va := bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding)) in
  let bytes := word_to_le_bytes w (read_xreg h (rvc_store_data_register encoding)) in
  let ram := sys_ram sys in
  (exists width rs1 rs2 offset, decode16 half = Some (I_Store width rs1 rs2 offset)) /\
  exists first data_txns data_tlb final_ram,
    scalar_compressed_store_split_start h va w = Some first /\
    store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) [] tlb
      va w bytes data_txns (StoreFault ExcStorePageFault address [] data_tlb) /\
    bus_txns_step bus data_txns ram final_ram /\
    (forall pa_low mid_tlb walk_low,
      translate_addr_direct cfg (hart_csr h) tlb (hart_priv h) AccStore va walk_low
        (TransOk pa_low mid_tlb) ->
      bus_txns_step bus walk_low ram ram ->
      forall addr byte, ic !! addr = Some byte ->
        bv_unsigned addr < bv_unsigned pa_low \/ bv_unsigned pa_low + first <= bv_unsigned addr).

Theorem scalar_exact_board_compressed_split_store_page_fault_policy_routes sys h half tlb ic address :
  scalar_exact_board_compressed_split_store_page_fault_policy sys h half tlb ic address ->
  scalar_exact_board_compressed_split_store_low_translation_route sys h half tlb \/
  scalar_exact_board_compressed_split_store_high_translation_route sys h half tlb ic.
Proof.
  unfold scalar_exact_board_compressed_split_store_page_fault_policy.
  cbv beta zeta.
  intros (Hdecode & first & data_txns & data_tlb & final_ram & Hgeometry & Hstore & Hdata & Hdisjoint).
  destruct (scalar_exact_board_compressed_split_store_page_fault_from_source h _ _ first tlb _
    data_txns address data_tlb (sys_ram sys) final_ram Hgeometry Hstore Hdata)
    as [(walk_low & _ & _ & _ & _ & Hfault & Hwalk_low) |
        (pa_low & mid_tlb & walk_low & walk_high & Hroute)].
  - left. split; [exact Hdecode|].
    exists first, ExcStorePageFault, walk_low.
    exact (conj Hgeometry (conj Hfault Hwalk_low)).
  - right. cbv beta zeta in Hroute.
    destruct Hroute as (_ & _ & _ & _ & Hlow & Hwalk_low & Hhigh & Hwalk_high & Hallow & Hrange).
    split; [exact Hdecode|].
    exists first, pa_low, mid_tlb, ExcStorePageFault, walk_low, walk_high.
    split; [exact Hgeometry|]. split; [exact Hlow|]. split; [exact Hwalk_low|].
    split; [exact Hhigh|]. split; [exact Hwalk_high|]. split; [exact Hallow|].
    exact (conj Hrange (Hdisjoint pa_low mid_tlb walk_low Hlow Hwalk_low)).
Qed.

Definition scalar_exact_board_observed_compressed_split_store_page_fault_ram_observation i s mem sys h waiting trace : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  exists address execution info,
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false (exception_code ExcStorePageFault) address) /\
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting (ST.Step_Execute (execution, info))) /\
      ST.instr_info_compressed info = true /\
      forall half fetch_txns tlb ic,
        ST.instr_info_instbits info = bv_zero_extend 32 half ->
        fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
        bus_txns_step bus fetch_txns (sys_ram sys) (sys_ram sys) ->
        scalar_exact_board_compressed_split_store_page_fault_policy sys h half tlb ic address.

Definition scalar_exact_board_observed_compressed_split_store_page_fault_ram_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    scalar_exact_board_observed_compressed_split_store_page_fault_ram_observation i s mem sys h waiting trace.

Theorem scalar_exact_board_observed_compressed_split_store_page_fault_ram_is_framed_run
    i s sys h waiting final final_mem trace :
  input_exit_wait i = false ->
  macro_ticks_once i ->
  boundary sys h s ->
  scalar_pmm_disabled s PrivM ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  scalar_exact_board_observed_compressed_split_store_page_fault_ram_observation i s (board_memory sys) sys h waiting trace ->
  exists sys' h' cause address txns,
    final_mem = board_memory sys' /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s
      waiting sys' h' final trace (mkHartMacroObservation (HTrap false cause address) txns).
Proof.
  intros Hexit Htick Hinvariant Hpmm Hrun.
  intros (address & execution & info & Hobserve & Htyped & Hcompressed & Hpolicy).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  pose proof Hobserve as Hobserve_fixed.
  rewrite Hexit in Hobserve_fixed, Htyped.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    (exception_code ExcStorePageFault) address execution info
    Hinvariant Hfixed Hobserve_fixed Htyped Hcompressed)
    as (_ & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & _).
  pose proof Hmatch as (Hfetch & Hbus & _).
  pose proof Hinvariant as (_ & Hcoherent & _).
  assert (Hsame : forall other_half other_txns other_tlb other_ic,
    ST.instr_info_instbits info = bv_zero_extend 32 other_half ->
    fetch_instr_direct cfg h other_txns
      (FetchOk 2 (zext32 other_half) (decode16 other_half) other_tlb other_ic) ->
    bus_txns_step bus other_txns (sys_ram sys) (sys_ram sys) ->
    other_half = half /\ other_tlb = tlb /\ other_ic = ic).
  { intros other_half other_txns other_tlb other_ic Hother_bits Hother_fetch Hother_bus.
    assert (Hsame_half : half = other_half).
    { apply bv_eq. rewrite Hbits in Hother_bits.
      apply (f_equal bv_unsigned) in Hother_bits.
      now rewrite !bv_zero_extend_unsigned in Hother_bits by (change (16 <= 32)%N; lia). }
    subst other_half.
    pose proof (scalar_exact_board_served_compressed_fetch_result_unique h (sys_ram sys)
      fetch_txns half tlb ic (sys_ram sys) other_txns half other_tlb other_ic (sys_ram sys)
      Hcoherent Hfetch Hbus Hother_fetch Hother_bus) as Hsame_result.
    injection Hsame_result as Hsame_tlb Hsame_ic.
    split; [reflexivity|]. now split. }
  destruct (scalar_exact_board_compressed_split_store_page_fault_policy_routes
    sys h half tlb ic address (Hpolicy half fetch_txns tlb ic Hbits Hfetch Hbus)) as [Hlow | Hhigh].
  - assert (Hroute : forall other_half other_txns other_tlb other_ic,
      ST.instr_info_instbits info = bv_zero_extend 32 other_half ->
      fetch_instr_direct cfg h other_txns
        (FetchOk 2 (zext32 other_half) (decode16 other_half) other_tlb other_ic) ->
      bus_txns_step bus other_txns (sys_ram sys) (sys_ram sys) ->
      scalar_exact_board_compressed_split_store_low_translation_route sys h other_half other_tlb).
    { intros other_half other_txns other_tlb other_ic Hbits' Hfetch' Hbus'.
      destruct (Hsame _ _ _ _ Hbits' Hfetch' Hbus') as (-> & -> & _). exact Hlow. }
    destruct (scalar_exact_board_reachable_observed_compressed_split_store_low_translation_trap
      initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
      (exception_code ExcStorePageFault) address execution info Hinvariant (fun _ => Hpmm)
      Hfixed Hobserve_fixed Htyped Hcompressed Hroute)
      as (half' & fetch_txns' & tlb' & ic' & exc & walk & _ & _ & _ & _ & _ & _ &
        Hsource & Hclock & Hnext & _ & Hmemory & Hcontrols).
    set (encoding := rvc_ordinary_store_encoding half').
    set (va := bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding))).
    set (htrap := apply_trap (set_icache (set_tlb h tlb') ic') false (exception_code exc) va).
    set (sys' := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
    exists sys', htrap, (exception_code ExcStorePageFault), address, (fetch_txns' ++ walk).
    split; [exact Hmemory|]. constructor; assumption.
  - assert (Hroute : forall other_half other_txns other_tlb other_ic,
      ST.instr_info_instbits info = bv_zero_extend 32 other_half ->
      fetch_instr_direct cfg h other_txns
        (FetchOk 2 (zext32 other_half) (decode16 other_half) other_tlb other_ic) ->
      bus_txns_step bus other_txns (sys_ram sys) (sys_ram sys) ->
      scalar_exact_board_compressed_split_store_high_translation_route sys h other_half other_tlb other_ic).
    { intros other_half other_txns other_tlb other_ic Hbits' Hfetch' Hbus'.
      destruct (Hsame _ _ _ _ Hbits' Hfetch' Hbus') as (-> & -> & ->). exact Hhigh. }
    destruct (scalar_exact_board_reachable_observed_compressed_split_store_high_translation_trap
      initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
      (exception_code ExcStorePageFault) address execution info Hinvariant (fun _ => Hpmm)
      Hfixed Hobserve_fixed Htyped Hcompressed Hroute)
      as (htrap & sys_final & txns & Hsource & Hclock & Hnext & _ & Hmemory & Hcontrols).
    exists sys_final, htrap, (exception_code ExcStorePageFault), address, txns.
    split; [exact Hmemory|]. constructor; assumption.
Qed.

Theorem scalar_exact_board_observed_compressed_split_store_page_fault_ram_is_framed i s mem :
  scalar_exact_board_observed_compressed_split_store_page_fault_ram_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  intros sys h waiting final final_mem trace -> Hinvariant Hpmm Hrun.
  exact (scalar_exact_board_observed_compressed_split_store_page_fault_ram_is_framed_run i s sys h waiting final final_mem trace
    Hexit Htick Hinvariant Hpmm Hrun (Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hrun)).
Qed.

Theorem scalar_exact_board_observed_compressed_split_store_page_fault_ram_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_compressed_split_store_page_fault_ram_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  destruct (scalar_exact_board_observed_compressed_split_store_page_fault_ram_is_framed
    i s (board_memory sys) Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hpmm Hrun)
    as (sys' & h' & cause & address & txns & Hmem & Hround).
  exists sys', h', (mkHartMacroObservation (HTrap false cause address) txns).
  exact (conj Hmem Hround).
Qed.

End ObservedCompressedSplitStorePageFault.
