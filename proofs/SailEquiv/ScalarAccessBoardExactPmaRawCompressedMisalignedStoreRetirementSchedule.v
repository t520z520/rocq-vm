(** * Replay actual misaligned compressed STORE retirement in the exact labelled RAM board *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ClockBridge ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaRetiredFetchWitness
  ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessRvcOrdinaryStoreDecode ScalarAccessRvcOrdinaryStoreDecodeInverse
  ScalarAccessBoardExactPmaCompressedSplitStoreLowTranslationTrap
  ScalarAccessBoardExactPmaRawCompressedStoreFaultSchedule
  ScalarAccessBoardExactPmaCompressedMisalignedStoreRetirement
  ScalarAccessBoardExactPmaMisalignedStoreRetiredData.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ObservedCompressedMisalignedStoreRetirement.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_misaligned_compressed_store_route sys h (half : word16) tlb ic : Prop :=
  let encoding := rvc_ordinary_store_encoding half in
  let w := rvc_store_width encoding in
  let va := bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding)) in
  let bytes := word_to_le_bytes w (read_xreg h (rvc_store_data_register encoding)) in
  (exists width rs1 rs2 offset, decode16 half = Some (I_Store width rs1 rs2 offset)) /\
  is_aligned va w = false /\
  scalar_exact_board_misaligned_store_ram_cache_policy (set_icache (set_tlb h tlb) ic)
    (sys_ram sys) va bytes ic (scalar_compressed_store_split_start h va w).

Definition scalar_exact_board_observed_compressed_misaligned_store_retirement_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s mem waiting trace HRetired /\
    forall info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) ->
      ST.instr_info_compressed info = true /\
      forall half fetch_txns tlb ic,
        ST.instr_info_instbits info = bv_zero_extend 32 half ->
        fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
        bus_txns_step bus fetch_txns (sys_ram sys) (sys_ram sys) ->
        scalar_exact_board_misaligned_compressed_store_route sys h half tlb ic.

Theorem scalar_exact_board_observed_compressed_misaligned_store_retirement_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_compressed_misaligned_store_retirement_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hrun)
    as (Hretired & Hpolicy).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  pose proof Hretired as Hretired_fixed.
  rewrite Hexit in Hretired_fixed, Hpolicy.
  destruct (scalar_exact_board_reachable_observed_retirement_fetch_bits
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    Hinvariant Hfixed Hretired_fixed)
    as (_ & info & fetch_txns & tlb & ic & fetched & t_fetch & Htyped & _ & Hkind).
  destruct (Hpolicy info Htyped) as (Hcompressed & Hroute).
  destruct Hkind as [(raw & Hbase & _ & _) | (half & _ & Hbits & Hmatch)];
    [congruence|].
  pose proof Hmatch as (Hfetch & Hbus & _).
  destruct (Hroute half fetch_txns tlb ic Hbits Hfetch Hbus)
    as ((w_source & rs1 & rs2 & offset & Hdecode) & Halign & Hphysical).
  pose proof (rvc_ordinary_store_bits_from_source_decode half w_source rs1 rs2 offset Hdecode) as Hform.
  set (encoding := rvc_ordinary_store_encoding half).
  set (va := bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding))).
  set (w := rvc_store_width encoding).
  set (split := scalar_compressed_store_split_start h va w).
  change (scalar_exact_board_misaligned_store_ram_cache_policy
    (set_icache (set_tlb h tlb) ic) (sys_ram sys) va
    (word_to_le_bytes w (read_xreg h (rvc_store_data_register encoding))) ic split)
    in Hphysical.
  assert (Hstore_route : scalar_exact_board_misaligned_store_retired_route
    (set_icache (set_tlb h tlb) ic) (sys_ram sys) va w
    (word_to_le_bytes w (read_xreg h (rvc_store_data_register encoding))) ic split).
  { destruct split as [first|] eqn:Hsplit.
    - destruct (scalar_compressed_store_split_geometry h va w first Hsplit)
        as (Hpaged & Hwidth & Hgeometry).
      exact (conj Hwidth (conj Hgeometry (conj Hpaged Hphysical))).
    - pose proof (ScalarAccessBoardExactPmaRawCompressedStoreFaultSchedule.scalar_compressed_store_singleton_geometry
        h va w Hsplit) as Hgeometry.
      exact (conj Hgeometry Hphysical). }
  pose proof Hinvariant as (Hreach & _ & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & _ & _ & _ & _ & Hmachine_pmm).
  destruct (scalar_exact_board_misaligned_compressed_store_retirement_reflects
    initial_ram disk sectors sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
    waiting final final_mem trace split
    Hinvariant Hform Hmatch Hpaging Hsatp Hstatus (Hmachine_pmm _ (fun _ => Hpmm)) Hlegal
    Halign Hstore_route Hfixed Hretired_fixed)
    as (data_tlb & buffer & data_txns & before_drains & final_ram & translated & t_active &
      _ & _ & _ & _ & Hsource & _ & Hmemory & _ & Hclock & Hnext & Hcontrols).
  set (retired := set_sbuf (retire_to (set_sbuf (set_icache (set_tlb h data_tlb) ic) buffer)
    (bv_add_Z (hart_pc h) 2)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board retired sys final_ram)).
  exists sys', retired,
    (mkHartMacroObservation HRetired ((fetch_txns ++ data_txns) ++ scalar_drain_txns buffer)).
  split; [exact Hmemory|]. constructor; assumption.
Qed.

End ObservedCompressedMisalignedStoreRetirement.
