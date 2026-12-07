(** * Replay observed split STORE traps without a supplied fault branch *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule MemComposition
  ScalarAccessPointerMask ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRawRamOutcomeSchedule ScalarAccessBoardExactPmaRawDataTrapOutcomeSchedule
  ScalarAccessBoardExactPmaReachableSplitStoreAdmissibleTrap ScalarAccessSourceBoardMacro
  ICacheBoundary DirectRelaxedBoard.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section SplitStoreTrapSchedule.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_split_store_admissible_trap_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists w (imm : bv 12) rs1 rs2 first tlb ic fetch_txns cause address,
      let raw := encode_store w imm rs1 rs2 in
      let cs := hart_csr h in
      let priv := hart_priv h in
      let va := bv_add (read_xreg h rs1) (sext64 imm) in
      let width := width_bytes_Z w in
      let bytes := word_to_le_bytes w (read_xreg h rs2) in
      let ram := sys_ram sys in
      hart_wait h = false /\
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step bus fetch_txns ram ram /\
      0 < first < width /\
      @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) /\
      translation_active cs (effective_priv cs priv AccStore) = true /\
      (forall pa walk tlb',
        translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
        bus_txns_step bus walk ram ram ->
        0x80000000 <= bv_unsigned pa) /\
      scalar_exact_board_split_store_accepted_routes_are_ram sys h tlb va first width bytes /\
      (forall data_txns trapped final_ram,
        hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
          (clint_mtime (sys_clint sys)) bus h ram
          (mkHartMacroObservation (HTrap false cause address) (fetch_txns ++ data_txns))
          trapped final_ram ->
        bus_txns_step bus data_txns ram final_ram ->
        icache_byte_matches_ram ram ic ->
        icache_byte_matches_ram final_ram ic) /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause address).

Theorem scalar_exact_board_observed_split_store_admissible_trap_is_framed i s mem :
  scalar_exact_board_observed_split_store_admissible_trap_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit) sys h waiting final final_mem trace Hmem Hinvariant Hpmm Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (w & imm & rs1 & rs2 & first & tlb & ic & fetch_txns & cause & address &
      Hwait & Hfetch & Hfetch_bus & Hbounds & Hsplit & Hactive & Hroute & Hram & Hcache & Hobserve).
  subst mem. rewrite Hexit, Htick in Hrun.
  pose proof Hobserve as Hobserve_exact. rewrite Hexit in Hobserve_exact.
  destruct (scalar_exact_board_reachable_split_store_admissible_trap initial_ram disk sectors
    sys h s (input_step_no i) w imm rs1 rs2 first fetch_txns tlb ic waiting final final_mem trace
    cause address Hinvariant Hwait Hpmm Hfetch Hfetch_bus Hbounds Hsplit Hactive Hroute Hram Hcache Hrun Hobserve_exact)
    as (fetched & t_fetch & fault_priv & context & fault_pc & executed & t_virtual & _ & _ & _ &
      exc & retained_tlb & data_txns & final_ram & trapped & sys' & _ & _ & _ & _ & Hmemory &
      Hram' & _ & _ & Hsource & Hclock & Hnext & Hcontrols).
  exists sys', trapped, cause, address, (fetch_txns ++ data_txns).
  split; [exact Hmemory|]. constructor; try assumption.
  rewrite Hram'. exact Hsource.
Qed.

Definition scalar_exact_board_ram_outcome_schedule_with_admissible_split_store_trap_input i s mem : Prop :=
  scalar_exact_board_ram_outcome_schedule_with_data_trap_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_split_store_admissible_trap_input i s mem.

Theorem scalar_exact_board_ram_outcome_schedule_with_admissible_split_store_trap_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_ram_outcome_schedule_with_admissible_split_store_trap_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm [Hprior | Hsplit] Hrun.
  - exact (scalar_exact_board_ram_outcome_schedule_with_data_trap_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hprior Hrun).
  - apply (scalar_exact_board_raw_ram_outcome_schedule_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hrun].
    right. now apply scalar_exact_board_observed_split_store_admissible_trap_is_framed.
Qed.

Theorem scalar_exact_board_replay_ram_outcome_schedule_with_admissible_split_store_trap_from_reset
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_ram_outcome_schedule_with_admissible_split_store_trap_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_ram_outcome_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  destruct (scalar_exact_board_replay_ram_outcome_schedule_from_reset initial_ram disk sectors
    scalar_exact_board_ram_outcome_schedule_with_admissible_split_store_trap_input inputs boundaries sf memf
    scalar_exact_board_ram_outcome_schedule_with_admissible_split_store_trap_matcher Hschedule)
    as (sysf & hf & observations & Hrounds & Hboundary & Hpmm & Hmemory).
  exists sysf, hf, observations. split; [exact Hrounds|]. split.
  - exact (scalar_exact_board_ram_outcome_schedule_is_relaxed initial_ram disk sectors
      sys0 h0 s0 inputs boundaries observations sysf hf Hrounds).
  - exact (conj Hboundary (conj Hpmm Hmemory)).
Qed.
End SplitStoreTrapSchedule.
