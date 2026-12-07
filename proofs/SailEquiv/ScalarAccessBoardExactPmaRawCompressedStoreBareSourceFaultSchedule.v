(** * Replay compressed Bare STORE protection faults from the served source result *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ScalarAccessRvcOrdinaryStoreDecode ScalarAccessBoardExactPmaObservedCompressedStoreBarePhysicalTrap
  ScalarAccessBoardExactPmaRawCompressedStoreBarePhysicalTrapSchedule ScalarAccessBareStoreSourceFault.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ObservedCompressedStoreBareSourceFault.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_aligned_compressed_store_bare_source_fault_route h (half : word16) tlb : Prop :=
  let encoding := rvc_ordinary_store_encoding half in
  let w := rvc_store_width encoding in
  let va := bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding)) in
  let bytes := word_to_le_bytes w (read_xreg h (rvc_store_data_register encoding)) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  (exists width rs1 rs2 offset, decode16 half = Some (I_Store width rs1 rs2 offset)) /\
  is_aligned va w = true /\
  translation_active cs (effective_priv cs priv AccStore) = false /\
  exists fva buffer1 tlb1,
    store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb va w bytes []
      (StoreFault ExcStoreAccessFault fva buffer1 tlb1).

Lemma scalar_exact_board_compressed_store_source_fault_has_protection_route h half tlb :
  scalar_exact_board_aligned_compressed_store_bare_source_fault_route h half tlb ->
  scalar_exact_board_aligned_compressed_store_bare_physical_route h half.
Proof.
  intros (Hdecode & Halign & Hbare & fva & buffer1 & tlb1 & Hsource).
  split; [exact Hdecode|]. split; [exact Halign|]. split; [exact Hbare|].
  destruct (scalar_aligned_bare_store_access_fault_is_protection _ _ _ _ _ _ _ _ _ _ _
    Halign Hbare Hsource) as (_ & _ & _ & Hprotection).
  exact Hprotection.
Qed.

Definition scalar_exact_board_observed_compressed_store_bare_source_fault_input i s mem : Prop :=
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
        scalar_exact_board_aligned_compressed_store_bare_source_fault_route h half tlb.

Lemma scalar_exact_board_compressed_store_bare_source_fault_is_admissible i s mem :
  scalar_exact_board_observed_compressed_store_bare_source_fault_input i s mem ->
  scalar_exact_board_observed_compressed_store_bare_physical_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  split; [exact Hexit|]. split; [exact Htick|].
  intros sys h waiting final final_mem trace Hmem Hboundary Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hboundary Hrun)
    as (cause & address & execution & info & Hobserve & Htyped & Hcompressed & Hsource).
  exists cause, address, execution, info.
  split; [exact Hobserve|]. split; [exact Htyped|]. split; [exact Hcompressed|].
  intros half fetch_txns tlb ic Hbits Hfetch Hbus.
  apply (scalar_exact_board_compressed_store_source_fault_has_protection_route h half tlb).
  exact (Hsource half fetch_txns tlb ic Hbits Hfetch Hbus).
Qed.

Theorem scalar_exact_board_observed_compressed_store_bare_source_fault_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_compressed_store_bare_source_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hpmm Hadmit Hrun.
  exact (scalar_exact_board_observed_compressed_store_bare_physical_trap_matcher initial_ram disk sectors
    i sys h s waiting final final_mem trace Hboundary Hpmm
    (scalar_exact_board_compressed_store_bare_source_fault_is_admissible
      i s (board_memory sys) Hadmit) Hrun).
Qed.

End ObservedCompressedStoreBareSourceFault.
