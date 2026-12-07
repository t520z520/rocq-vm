(** * Typed base LOAD and STORE retirement in the exact labelled RAM schedule *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast Decode Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull
  SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule MemComposition
  ScalarAccessRawLoadStoreEncoding ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaReachableLoadReflect ScalarAccessBoardExactPmaReachableStoreReflect
  ScalarAccessBoardExactPmaObservedRamRound ScalarAccessBoardExactPmaRamOutcomeAdapters
  ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ObservedBaseRamRetirement.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

(** The raw fields choose the instruction and its data-route guard. The LOAD
    guard is checked against the actual sampled fetch endpoint. The STORE
    guard allows ICache overlap when the cached bytes remain valid. *)
Definition scalar_exact_board_observed_base_ram_retirement_route sys h s raw : Prop :=
  let funct3 := bv_unsigned (bv_extract 12 3 raw) in
  let rs := bv_extract 15 5 raw in
  let load_imm := bv_extract 20 12 raw in
  let rd := bv_extract 7 5 raw in
  let store_imm := scalar_raw_store_immediate raw in
  let rs2 := bv_extract 20 5 raw in
  (bv_extract 0 7 raw = Z_to_bv 7 0x03 /\ funct3 <> 7 /\
    forall w signed,
      decode32 raw = Some (I_Load w signed rd rs (sext64 load_imm)) ->
      forall fetched t_fetch,
        sail_run handle (Sail.fetch tt)
          (sample_retirement_state (sail_mip_before_callback s), board_memory sys)
          (ST.F_Base raw) (fetched, board_memory sys) t_fetch ->
        scalar_exact_board_ram_load_route sys h w signed load_imm rs rd fetched) \/
  (bv_extract 0 7 raw = Z_to_bv 7 0x23 /\ funct3 < 4 /\
    forall w,
      decode32 raw = Some (I_Store w rs rs2 (sext64 store_imm)) ->
      scalar_exact_board_ram_store_route sys h w store_imm rs rs2 /\
      scalar_exact_board_ram_store_icache_compatible sys h w store_imm rs rs2).

Definition scalar_exact_board_observed_base_ram_retirement_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      scalar_exact_board_observed_base_ram_retirement_route sys h s (ST.instr_info_instbits info).

Theorem scalar_exact_board_observed_base_ram_retirement_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_base_ram_retirement_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hrun)
    as (info & Htyped & Hcompressed & Hroute).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  assert (Hretired : sail_macro_observes_hart_outcome handle (input_step_no i) false
    s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome.
    change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
    rewrite Hactive.
    exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))).
    exact (conj Htyped eq_refl). }
  set (raw := ST.instr_info_instbits info) in *.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info raw
    Hinvariant Hfixed Hretired ltac:(now rewrite Hactive) Hcompressed eq_refl)
    as (_ & txns & tlb & ic & fetched & t_fetch & Hmatch & _).
  destruct Hmatch as (_ & _ & _ & Hfetch & _).
  assert (Hfetch_encoded : forall encoded, raw = encoded ->
    sail_run handle (Sail.fetch tt)
      (sample_retirement_state (sail_mip_before_callback s), board_memory sys)
      (ST.F_Base encoded) (fetched, board_memory sys) t_fetch).
  { intros encoded <-. exact Hfetch. }
  assert (Hcovered : scalar_exact_board_observed_ram_round_covered_with_cache_policy
    scalar_exact_board_ram_store_icache_compatible i sys h s waiting trace).
  { split; [exact Hexit|]. split; [exact Htick|]. split; [exact Hretired|].
    destruct Hroute as [(Hop & Hsupported & Hdata) | (Hop & Hsupported & Hdata)].
    - destruct (scalar_raw_load_candidate raw Hop Hsupported)
        as (w & signed & Hwidth & Hencoding & Hdecode).
      left.
      exists w, signed, (bv_extract 20 12 raw), (bv_extract 15 5 raw), (bv_extract 7 5 raw),
        fetched, t_fetch.
      split; [exact Hwidth|]. split.
      + exact (Hfetch_encoded _ Hencoding).
      + exact (Hdata w signed Hdecode fetched t_fetch Hfetch).
    - destruct (scalar_raw_store_candidate raw Hop Hsupported) as (w & Hencoding & Hdecode).
      right.
      exists w, (scalar_raw_store_immediate raw), (bv_extract 15 5 raw), (bv_extract 20 5 raw),
        fetched, t_fetch.
      split.
      + exact (Hfetch_encoded _ Hencoding).
      + exact (Hdata w Hdecode). }
  destruct (scalar_exact_board_covered_retirement_outcome_round
    scalar_exact_board_ram_store_icache_compatible initial_ram disk sectors i sys h s waiting
    final final_mem trace scalar_exact_board_ram_store_icache_compatible_sound
    Hinvariant Hpmm Hcovered Hrun) as (sys' & h' & txns_data & Hmem & Hround).
  exists sys', h', (mkHartMacroObservation HRetired txns_data).
  exact (conj Hmem Hround).
Qed.

End ObservedBaseRamRetirement.
