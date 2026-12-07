(** * Frame raw split STORE traps using the compatible low committed bytes *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MemComposition MacroSchedule
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ScalarAccessRawLoadStoreEncoding ScalarAccessBoardExactPmaReachableSplitStoreAdmissibleTrap
  ScalarAccessBoardExactPmaReachableSplitStoreTrapWithLowBytes.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section RawSplitStoreTrap.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_raw_split_store_low_byte_cache_trap_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists raw tlb ic fetch_txns cause address,
      let imm := scalar_raw_store_immediate raw in
      let rs1 := bv_extract 15 5 raw in
      let rs2 := bv_extract 20 5 raw in
      let cs := hart_csr h in
      let priv := hart_priv h in
      let va := bv_add (read_xreg h rs1) (sext64 imm) in
      let ram := sys_ram sys in
      hart_wait h = false /\
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step bus fetch_txns ram ram /\
      bv_extract 0 7 raw = Z_to_bv 7 0x23 /\ bv_unsigned (bv_extract 12 3 raw) < 4 /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause address) /\
      forall w,
        decode32 raw = Some (I_Store w rs1 rs2 (sext64 imm)) ->
        let width := width_bytes_Z w in
        let bytes := word_to_le_bytes w (read_xreg h rs2) in
        exists first,
          0 < first < width /\
          @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) /\
          translation_active cs (effective_priv cs priv AccStore) = true /\
          (forall pa walk tlb',
            translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
            bus_txns_step bus walk ram ram ->
            0x80000000 <= bv_unsigned pa) /\
          scalar_exact_board_split_store_accepted_routes_are_ram sys h tlb va first width bytes /\
          scalar_exact_board_split_store_low_byte_cache sys h tlb va first bytes ic.

Theorem scalar_exact_board_observed_raw_split_store_low_byte_cache_trap_is_framed i s mem :
  scalar_exact_board_observed_raw_split_store_low_byte_cache_trap_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit) sys h waiting final final_mem trace Hmem Hinvariant Hpmm Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (raw & tlb & ic & fetch_txns & cause & address & Hwait & Hfetch & Hbus & Hop & Hsupported &
      Hobserve & Hshape).
  destruct (scalar_raw_store_candidate raw Hop Hsupported) as (w & Hraw & Hdecode).
  destruct (Hshape w Hdecode) as (first & Hbounds & Hsplit & Hactive & Hbase & Hram & Hcache).
  subst mem. rewrite Hexit, Htick in Hrun.
  pose proof Hobserve as Hobserve_exact. rewrite Hexit in Hobserve_exact.
  destruct (scalar_exact_board_reachable_split_store_admissible_trap_with_low_byte_cache
    initial_ram disk sectors sys h s (input_step_no i) w (scalar_raw_store_immediate raw)
    (bv_extract 15 5 raw) (bv_extract 20 5 raw) first fetch_txns tlb ic waiting final final_mem trace
    cause address Hinvariant Hwait Hpmm ltac:(now rewrite <- Hraw) Hbus Hbounds Hsplit Hactive Hbase
    Hram Hcache Hrun Hobserve_exact)
    as (fetched & t_fetch & fault_priv & context & fault_pc & executed & t_virtual & _ & _ & _ &
      exc & retained_tlb & data_txns & final_ram & trapped & sys' & _ & _ & _ & _ & Hmemory &
      Hram' & _ & _ & Hsource & Hclock & Hnext & Hcontrols).
  exists sys', trapped, cause, address, (fetch_txns ++ data_txns).
  split; [exact Hmemory|]. constructor; try assumption.
  rewrite Hram'. exact Hsource.
Qed.

End RawSplitStoreTrap.
