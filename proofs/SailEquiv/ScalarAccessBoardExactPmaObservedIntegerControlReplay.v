(** * Give covered observed integer control and word-load rounds exact RAM labels *)
From Stdlib Require Import ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailMacro SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  DirectRelaxedBoard ScalarAccessPointerMask ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaObservedIntegerRamReplay
  ScalarAccessBoardExactPmaObservedBranch ScalarAccessBoardExactPmaObservedJump
  ScalarAccessBoardExactPmaMulDivSchedule ScalarAccessBoardExactPmaRawCompressedWordLoadRetirementSchedule
  ScalarAccessBoardExactPmaRawCompressedWordStoreRetirementSchedule
  ScalarAccessBoardExactPmaUpperSchedule ScalarAccessBoardExactPmaObservedCompressedControl
  ScalarAccessBoardExactPmaRawCompressedWordLoadTranslationTrapSchedule ScalarAccessBoardExactPmaObservedFence
  ScalarAccessBoardExactPmaObservedFenceFields.

Open Scope Z_scope.

Section ObservedIntegerControlReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_integer_control_input i s mem : Prop :=
  scalar_exact_board_observed_integer_ram_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_base_branch_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_jump_input i s mem \/
  scalar_exact_board_raw_mul_div_input i s mem \/
  scalar_exact_board_observed_compressed_word_load_retirement_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_word_store_retirement_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_upper_input i s mem \/
  scalar_exact_board_observed_compressed_control_input i s mem \/
  scalar_exact_board_observed_compressed_word_load_translation_trap_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_fence_input i s mem \/
  scalar_exact_board_observed_fence_fields_input i s mem.

Theorem scalar_exact_board_observed_integer_control_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_integer_control_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm
    [Hprior | [Hbranch | [Hjump | [Hmul | [Hload | [Hstore | [Hupper | [Hcontrol | [Htrap | [Hfence | Hfence_fields]]]]]]]]]] Hrun.
  - exact (scalar_exact_board_observed_integer_ram_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hprior Hrun).
  - exact (scalar_exact_board_observed_base_branch_outcome_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hbranch Hrun).
  - exact (scalar_exact_board_observed_jump_ram_outcome_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hjump Hrun).
  - exact (scalar_exact_board_raw_mul_div_outcome_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hmul Hrun).
  - exact (scalar_exact_board_observed_compressed_word_load_retirement_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hload Hrun).
  - exact (scalar_exact_board_observed_compressed_word_store_retirement_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hstore Hrun).
  - exact (scalar_exact_board_observed_upper_outcome_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hupper Hrun).
  - exact (scalar_exact_board_observed_compressed_control_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hcontrol Hrun).
  - exact (scalar_exact_board_observed_compressed_word_load_translation_trap_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Htrap Hrun).
  - exact (scalar_exact_board_observed_fence_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hfence Hrun).
  - exact (scalar_exact_board_observed_fence_fields_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hfence_fields Hrun).
Qed.

Theorem scalar_exact_board_replay_observed_integer_control_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_observed_integer_control_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_ram_outcome_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  destruct (scalar_exact_board_replay_ram_outcome_schedule_from_reset initial_ram disk sectors
    scalar_exact_board_observed_integer_control_input inputs boundaries sf memf
    scalar_exact_board_observed_integer_control_matcher Hschedule)
    as (sysf & hf & observations & Hrounds & Hfinal).
  exists sysf, hf, observations. split; [exact Hrounds|]. split.
  - exact (scalar_exact_board_ram_outcome_schedule_is_relaxed initial_ram disk sectors
      sys0 h0 s0 inputs boundaries observations sysf hf Hrounds).
  - exact Hfinal.
Qed.

End ObservedIntegerControlReplay.
