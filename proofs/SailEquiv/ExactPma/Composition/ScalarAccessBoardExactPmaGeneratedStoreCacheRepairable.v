(** Generated actual STORE runs can be reflected before cache repair.  The
    generated Sail run remains the authoritative state/memory endpoint. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions gmap.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamStore.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailMacroOutcome.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailBoardInputs.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import MemComposition.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardBoundaryComposition.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaReachableDataProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaActualBaseFetchMatchLean.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredNoInterrupt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaSplitStoreExecuteReflect.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaReachableStoreBeforeCacheRepair.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaCacheRepairableSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaCacheRepairableRound.
From RocqVMProofs.SailEquiv Require Import SailRunBindInversion.
From RocqVMProofs.SailEquiv Require Import ScalarAccessObservedRetirementActive.

Import ListNotations.
Open Scope Z_scope.

Local Definition generated_store_board := sail_rva20s64_board_config 0x80000000.
Local Definition generated_store_handle := sail_scalar_physical_effects generated_store_board.
Local Definition generated_store_mem sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section GeneratedStoreRound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).
Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

(** The store witness is the STORE arm of the existing observed-RAM coverage;
    separating it here avoids admitting a generated LOAD in this adapter. *)
Theorem scalar_exact_board_generated_store_cache_repairable_round
    i sys h s waiting final final_mem trace
    w (imm : bv 12) rs1 rs2 fetched t_fetch :
  boundary sys h s ->
  scalar_pmm_disabled s PrivM ->
  (input_exit_wait i = false /\ macro_ticks_once i /\
    sail_macro_observes_hart_outcome generated_store_handle (input_step_no i)
      false s (generated_store_mem sys) waiting trace HRetired) ->
  sail_run generated_store_handle (Sail.fetch tt)
    (sample_retirement_state (sail_mip_before_callback s), generated_store_mem sys)
    (ST.F_Base (encode_store w imm rs1 rs2)) (fetched, generated_store_mem sys) t_fetch ->
  scalar_exact_board_ram_store_repair_route sys h w imm rs1 rs2 ->
  sail_macro_step generated_store_handle (input_step_no i) (input_exit_wait i)
    (input_tick i) s (generated_store_mem sys) waiting final final_mem trace ->
  exists sys1 h1 observation,
    final_mem = generated_store_mem sys1 /\
    waiting = false /\
    scalar_exact_board_cache_repairable_round initial_ram disk sectors
      i sys h s waiting sys1 h1 final trace observation.
Proof.
  intros Hinv Hpmm (Hexit & Htick & Hobserved) Hfetch Hroute Hactual.
  pose proof Hinv as (_ & _ & Hboundary).
  pose proof (scalar_source_hart_active_from_retirement generated_store_handle
    (input_step_no i) false h s (generated_store_mem sys) waiting trace
    (scalar_exact_boundary_hart _ _ _ _ Hboundary) Hobserved) as Hwait.
  assert (Hfixed : sail_macro_step generated_store_handle (input_step_no i)
      false (fun _ => true) s (generated_store_mem sys) waiting final final_mem trace).
  {
    rewrite Hexit in Hactual.
    unfold sail_macro_step, sail_macro_program in *.
    apply sail_run_bind_decompose in Hactual.
    destruct Hactual as (result & middle & before & after & Hmain & Hclock & ->).
    eapply sail_run_bind; [exact Hmain|]. now rewrite Htick in Hclock.
  }
  destruct (scalar_exact_board_reachable_observed_ram_store_before_cache_repair
      initial_ram disk sectors sys h s (input_step_no i) w imm rs1 rs2 fetched t_fetch
      waiting final final_mem trace Hinv Hwait Hfetch (fun _ => Hpmm) Hroute Hfixed Hobserved)
    as (fetch_txns & data_txns & retired & final_ram & Hsource & Hclocked
      & Hreach & Hboundary1 & Hwaiting & Hmemory & Hcontrols).
  set (sys1 := scalar_source_board_tick (scalar_source_board retired sys final_ram)).
  set (observation := mkHartMacroObservation HRetired (fetch_txns ++ data_txns)).
  exists sys1, retired, observation.
  split.
  - change (final_mem = generated_store_mem sys1).
    rewrite Hmemory. reflexivity.
  - split; [exact Hwaiting|]. constructor.
    + exact Hsource.
    + change (sail_macro_observes_hart_outcome generated_store_handle
        (input_step_no i) (input_exit_wait i) s (generated_store_mem sys) waiting trace HRetired).
      now rewrite Hexit.
    + exact Hclocked.
    + unfold scalar_exact_board_weak_repair_boundary.
      split; [exact Hreach|exact Hboundary1].
    + exact Hcontrols.
Qed.

Definition scalar_exact_board_generated_store_repair_admission
    (i : macro_input) (s : ST.regstate) (mem : SailPhysicalMemory) : Prop :=
  forall sys h,
    mem = generated_store_mem sys ->
    boundary sys h s ->
    forall waiting final final_mem trace,
      sail_macro_step generated_store_handle (input_step_no i) (input_exit_wait i)
        (input_tick i) s mem waiting final final_mem trace ->
      input_exit_wait i = false /\
      macro_ticks_once i /\
      sail_macro_observes_hart_outcome generated_store_handle (input_step_no i)
        false s mem waiting trace HRetired /\
      exists w (imm : bv 12) rs1 rs2 fetched t_fetch,
        sail_run generated_store_handle (Sail.fetch tt)
          (sample_retirement_state (sail_mip_before_callback s), mem)
          (ST.F_Base (encode_store w imm rs1 rs2)) (fetched, mem) t_fetch /\
        scalar_exact_board_ram_store_repair_route sys h w imm rs1 rs2.

Theorem scalar_exact_board_generated_store_repair_matcher :
  scalar_exact_board_cache_repairable_matcher initial_ram disk sectors
    scalar_exact_board_generated_store_repair_admission.
Proof.
  intros i sys h s waiting final final_mem trace Hinv Hpmm Hadmit Hrun.
  destruct (Hadmit sys h eq_refl Hinv waiting final final_mem trace Hrun)
    as (Hexit & Htick & Hretired & w & imm & rs1 & rs2 & fetched & t_fetch & Hfetch & Hroute).
  destruct (scalar_exact_board_generated_store_cache_repairable_round
    i sys h s waiting final final_mem trace w imm rs1 rs2 fetched t_fetch
    Hinv Hpmm (conj Hexit (conj Htick Hretired)) Hfetch Hroute Hrun)
    as (sys1 & h1 & observation & Hmem1 & _ & Hround).
  destruct (scalar_exact_board_cache_repairable_round_relaxed initial_ram disk sectors
    i sys h s waiting sys1 h1 final trace observation Hround)
    as (sys2 & h2 & _ & Hrepair & Hinv2 & Hmem2).
  exists sys1, h1, observation, sys2, h2.
  exact (conj Hmem1 (conj Hround (conj Hrepair (conj (eq_sym Hmem2) Hinv2)))).
Qed.

End GeneratedStoreRound.
