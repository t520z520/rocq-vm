(** * Infer initial activity from a raw split STORE trap *)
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
  ScalarAccessRawLoadStoreEncoding ScalarAccessBoardExactPmaObservedActive
  ScalarAccessBoardExactPmaRawComputedSplitStoreTrap
  ScalarAccessBoardExactPmaReachableSplitStoreAdmissibleTrap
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

Definition scalar_exact_board_observed_raw_computed_split_store_trap_auto_active_input i s mem : Prop :=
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
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step bus fetch_txns ram ram /\
      bv_extract 0 7 raw = Z_to_bv 7 0x23 /\ bv_unsigned (bv_extract 12 3 raw) < 4 /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause address) /\
      forall w,
        decode32 raw = Some (I_Store w rs1 rs2 (sext64 imm)) ->
        let width := width_bytes_Z w in
        let bytes := word_to_le_bytes w (read_xreg h rs2) in
        let first := 4096 - bv_unsigned va mod 4096 in
        first < width /\
        translation_active cs (effective_priv cs priv AccStore) = true /\
        scalar_exact_board_split_store_accepted_routes_are_ram sys h tlb va first width bytes /\
        scalar_exact_board_split_store_low_byte_cache sys h tlb va first bytes ic.

Theorem scalar_exact_board_observed_raw_computed_split_store_trap_auto_active_accepted i s mem :
  scalar_exact_board_observed_raw_computed_split_store_trap_auto_active_input i s mem ->
  scalar_exact_board_observed_raw_computed_split_store_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  split; [exact Hexit|]. split; [exact Htick|].
  intros sys h waiting final final_mem trace Hmem Hboundary Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hboundary Hrun)
    as (raw & tlb & ic & fetch_txns & cause & address & Hfetch & Hbus & Hop & Hsupported
      & Hobserve & Hshape).
  assert (Hwait : hart_wait h = false).
  { pose proof Hboundary as (_ & _ & Hrelated).
    subst mem. rewrite Hexit, Htick in Hrun. rewrite Hexit in Hobserve.
    exact (scalar_exact_board_synchronous_trap_starts_active 0x80000000 sys h s
      (input_step_no i) waiting final final_mem trace cause address Hrelated Hrun Hobserve). }
  exists raw, tlb, ic, fetch_txns, cause, address.
  exact (conj Hwait (conj Hfetch (conj Hbus (conj Hop (conj Hsupported (conj Hobserve Hshape)))))).
Qed.

Theorem scalar_exact_board_observed_raw_computed_split_store_trap_auto_active_is_framed i s mem :
  scalar_exact_board_observed_raw_computed_split_store_trap_auto_active_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros Hauto.
  apply scalar_exact_board_observed_raw_computed_split_store_trap_is_framed.
  now apply scalar_exact_board_observed_raw_computed_split_store_trap_auto_active_accepted.
Qed.

End RawSplitStoreTrap.
