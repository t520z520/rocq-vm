(** * Frame actual raw Bare aligned LOAD traps without a trace frame *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus SailScalarPhysicalBus
  SeqMacroOutcome BoundaryOutcomeAgreement MemComposition MacroSchedule ICacheBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardTraceRegisterFrame
  ScalarAccessBoardExactPmaRawRamOutcomeSchedule ScalarAccessRawLoadStoreEncoding
  ScalarAccessBoardExactPmaReachableBareAlignedLoadTrap
  ScalarAccessBoardExactPmaObservedActive
  ScalarAccessBoardExactPmaReachableBareAlignedLoadTrapControls.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section RawBareAlignedLoadTrapControls.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_raw_bare_aligned_load_trap_with_controls_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists raw tlb ic fetch_txns cause address,
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccLoad in
      let imm := bv_extract 20 12 raw in
      let rs := bv_extract 15 5 raw in
      let rd := bv_extract 7 5 raw in
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      let ram := sys_ram sys in
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step bus fetch_txns ram ram /\
      bv_extract 0 7 raw = Z_to_bv 7 0x03 /\ bv_unsigned (bv_extract 12 3 raw) <> 7 /\
      translation_active cs eff = false /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause address) /\
      forall w signed,
        decode32 raw = Some (I_Load w signed rd rs (sext64 imm)) ->
        is_aligned va w = true /\
        (pmp_check (csr_pmp cs) eff va w AccLoad = false \/
         pma_check_access cfg va w AccLoad false false = None).

Theorem scalar_exact_board_observed_raw_bare_aligned_load_trap_with_controls_is_framed i s mem :
  scalar_exact_board_observed_raw_bare_aligned_load_trap_with_controls_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit) sys h waiting final final_mem trace Hmem Hinvariant Hpmm Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (raw & tlb & ic & fetch_txns & cause & address & Hfetch & Hbus & Hop & Hsupported &
      Hbare & Hobserve & Hshape).
  subst mem. rewrite Hexit, Htick in Hrun.
  pose proof Hobserve as Hobserve_exact. rewrite Hexit in Hobserve_exact.
  assert (Hwait : hart_wait h = false).
  { pose proof Hinvariant as (_ & _ & Hboundary).
    exact (scalar_exact_board_synchronous_trap_starts_active 0x80000000 sys h s
      (input_step_no i) waiting final final_mem trace cause address Hboundary Hrun Hobserve_exact). }
  destruct (scalar_raw_load_candidate raw Hop Hsupported) as (w & signed & Hwidth & Hraw & Hdecode).
  destruct (Hshape w signed Hdecode) as (Halign & Hdenied).
  set (imm := bv_extract 20 12 raw).
  set (rs := bv_extract 15 5 raw).
  set (rd := bv_extract 7 5 raw).
  assert (Hencoded : fetch_instr_direct cfg h fetch_txns
    (FetchOk 4 (encode_load w signed imm rs rd) (decode32 (encode_load w signed imm rs rd)) tlb ic)).
  { unfold imm, rs, rd. now rewrite <- Hraw. }
  pose proof (scalar_exact_board_reachable_bare_aligned_load_trap_controls_from_source_fetch
    initial_ram disk sectors sys h s (input_step_no i) w signed imm rs rd tlb ic fetch_txns
    waiting final final_mem trace cause address Hinvariant Hwait Hwidth Hencoded Hbus Hpmm Halign
    Hbare Hdenied Hrun Hobserve_exact) as Hcontrols.
  destruct (scalar_exact_board_reachable_bare_aligned_load_protection_trap_from_source_fetch
    initial_ram disk sectors sys h s (input_step_no i) w signed imm rs rd tlb ic fetch_txns
    waiting final final_mem trace cause address Hinvariant Hwait Hwidth Hencoded Hbus Hpmm Halign
    Hbare Hdenied Hrun Hobserve_exact)
    as (trapped & sys' & _ & _ & _ & Hmemory & _ & _ & _ & Hram & Hsource & Hclock & Hnext & _).
  exists sys', trapped, cause, address, fetch_txns.
  split; [exact Hmemory|]. constructor; try assumption.
  now rewrite Hram.
Qed.
End RawBareAlignedLoadTrapControls.
