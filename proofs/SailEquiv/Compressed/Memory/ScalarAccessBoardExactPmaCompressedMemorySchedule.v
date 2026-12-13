(** * Add actual compressed STORE retirement to exact labelled reset schedules *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  DirectRelaxedBoard ScalarAccessPointerMask ScalarAccessSourceBoardMacro
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaCompressedLoadSchedule
  ScalarAccessBoardExactPmaObservedCompressedStore ScalarAccessRvcMemoryDecode.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ExactObservedCompressedRam.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_compressed_store_retirement_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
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
        scalar_exact_board_aligned_compressed_store_route sys h half tlb ic.

Definition scalar_exact_board_observed_ram_and_compressed_memory_admissible i s mem : Prop :=
  scalar_exact_board_observed_ram_and_compressed_load_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_store_retirement_input i s mem.

Theorem scalar_exact_board_observed_ram_and_compressed_memory_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_ram_and_compressed_memory_admissible.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm [Hprior | Hcompressed] Hrun.
  - exact (scalar_exact_board_observed_ram_and_compressed_load_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hprior Hrun).
  - destruct Hcompressed as (Hexit & Htick & Hadmit).
    destruct (Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hrun) as (Hretired & Hpolicy).
    pose proof Hrun as Hfixed. rewrite Hexit, Htick in Hfixed.
    pose proof Hretired as Hretired_fixed. rewrite Hexit in Hretired_fixed, Hpolicy.
    destruct (scalar_exact_board_reachable_observed_compressed_store_retires initial_ram disk sectors
      sys h s (input_step_no i) waiting final final_mem trace Hinvariant (fun _ => Hpmm)
      Hfixed Hretired_fixed Hpolicy)
      as (info & half & fetch_txns & tlb & ic & pa & walk & retired & _ & _ & _ & _ & _ & _ &
        _ & _ & Hsource & Hclock & Hnext & _ & Hmemory & Hcontrols).
    set (bytes := word_to_le_bytes W8 (read_xreg h (rvc_doubleword_operand half))).
    set (drain := scalar_drain_txns (sbuf_enqueue_bytes_aux pa bytes)).
    set (sys' := scalar_source_board_tick (scalar_source_board retired sys (mem_write_bytes (sys_ram sys) pa bytes))).
    exists sys', retired, (mkHartMacroObservation HRetired ((fetch_txns ++ walk) ++ drain)).
    split; [exact Hmemory|]. constructor; assumption.
Qed.

Theorem scalar_exact_board_replay_observed_ram_and_compressed_memory_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_observed_ram_and_compressed_memory_admissible
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_ram_outcome_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  destruct (scalar_exact_board_replay_ram_outcome_schedule_from_reset initial_ram disk sectors
    scalar_exact_board_observed_ram_and_compressed_memory_admissible inputs boundaries sf memf
    scalar_exact_board_observed_ram_and_compressed_memory_matcher Hschedule)
    as (sysf & hf & observations & Hreplay & Hfinal).
  exists sysf, hf, observations. split; [exact Hreplay|]. split; [|exact Hfinal].
  exact (scalar_exact_board_ram_outcome_schedule_is_relaxed initial_ram disk sectors
    sys0 h0 s0 inputs boundaries observations sysf hf Hreplay).
Qed.

End ExactObservedCompressedRam.
