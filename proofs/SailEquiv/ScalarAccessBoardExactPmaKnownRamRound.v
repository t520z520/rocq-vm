(** * Derive a covered RAM round from its served source instruction fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull
  SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule MemComposition
  ScalarAccessPointerMask ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessBoardExactPmaReachableLoadReflect ScalarAccessBoardExactPmaReachableStoreReflect
  ScalarAccessBoardExactPmaObservedRamRound ScalarAccessBoardExactPmaObservedRamSchedule
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_known_ram_round_covered_with_cache_policy `{FloatOps}
    (policy : scalar_exact_board_ram_store_cache_policy) i sys h s waiting trace : Prop :=
  let ram := sys_ram sys in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\ macro_ticks_once i /\
  sail_macro_observes_hart_outcome handle (input_step_no i) false s
    (board_memory sys) waiting trace HRetired /\
  exists txns raw tlb ic,
    fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step bus txns ram ram /\
    ((exists w signed (imm : bv 12) rs rd,
        (w = W8 -> signed = true) /\ raw = encode_load w signed imm rs rd /\
        (forall fetched t_fetch,
          scalar_exact_board_fetch_match h sampled (sys_rom sys) ram txns
            (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
          scalar_exact_board_ram_load_route sys h w signed imm rs rd fetched)) \/
     (exists w (imm : bv 12) rs1 rs2,
        raw = encode_store w imm rs1 rs2 /\
        scalar_exact_board_ram_store_route sys h w imm rs1 rs2 /\
        policy sys h w imm rs1 rs2)).

Definition scalar_exact_board_known_ram_round_covered `{FloatOps} i sys h s waiting trace : Prop :=
  scalar_exact_board_known_ram_round_covered_with_cache_policy scalar_exact_board_ram_store_icache_disjoint i sys h s waiting trace.

Theorem scalar_exact_board_covered_ram_round_from_source_fetch_with_cache_policy `{FloatOps}
    (policy : scalar_exact_board_ram_store_cache_policy) initial_ram disk sectors i sys h s waiting trace :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_known_ram_round_covered_with_cache_policy policy i sys h s waiting trace ->
  scalar_exact_board_observed_ram_round_covered_with_cache_policy policy i sys h s waiting trace.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (Hexit & Htick & Hretired & txns & raw & tlb & ic & Hfetch & Hbus & Hcases).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors
    sys h s Hreach Hboundary) as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule sys h s
    txns raw tlb ic (sys_ram sys) Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  pose proof Hmatch as (_ & _ & _ & Hactual & _).
  split; [exact Hexit|]. split; [exact Htick|].
  split; [exact Hretired|].
  destruct Hcases as [(w & signed & imm & rs & rd & Hwidth & -> & Hroute)
    | (w & imm & rs1 & rs2 & -> & Hroute & Havoid)].
  - left. exists w, signed, imm, rs, rd, fetched, t_fetch.
    exact (conj Hwidth (conj Hactual (Hroute fetched t_fetch Hmatch))).
  - right. exists w, imm, rs1, rs2, fetched, t_fetch.
    exact (conj Hactual (conj Hroute Havoid)).
Qed.

Theorem scalar_exact_board_covered_ram_round_from_source_fetch `{FloatOps}
    initial_ram disk sectors i sys h s waiting trace :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_known_ram_round_covered i sys h s waiting trace ->
  scalar_exact_board_observed_ram_round_covered i sys h s waiting trace.
Proof.
  exact (scalar_exact_board_covered_ram_round_from_source_fetch_with_cache_policy
    scalar_exact_board_ram_store_icache_disjoint initial_ram disk sectors i sys h s waiting trace).
Qed.

Section KnownRamSchedules.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_known_ram_schedule_input i s mem : Prop :=
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    scalar_exact_board_known_ram_round_covered i sys h s waiting trace.

Theorem scalar_exact_board_known_ram_schedule_is_covered s mem inputs boundaries sf memf :
  sail_macro_schedule handle scalar_exact_board_known_ram_schedule_input
    s mem inputs boundaries sf memf ->
  sail_macro_schedule handle
    (scalar_exact_board_observed_ram_schedule_input initial_ram disk sectors)
    s mem inputs boundaries sf memf.
Proof.
  induction 1 as [s mem | s mem i waiting s1 mem1 trace inputs boundaries sf memf
    Hknown Hrun Htail IH].
  - constructor.
  - econstructor; [|exact Hrun|exact IH].
    intros sys h observed final final_mem tr Hmem Hinvariant Hactual.
    apply (scalar_exact_board_covered_ram_round_from_source_fetch initial_ram disk sectors
      i sys h s observed tr Hinvariant).
    exact (Hknown sys h observed final final_mem tr Hmem Hinvariant Hactual).
Qed.

Theorem scalar_exact_board_replay_known_ram_schedule_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_known_ram_schedule_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_exact_board_realizes_observed_ram_schedule initial_ram disk sectors
      sys0 h0 s0 inputs boundaries sysf hf /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sysf hf sf /\
    scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  apply (scalar_exact_board_replay_observed_ram_schedule_from_reset
    initial_ram disk sectors inputs boundaries sf memf).
  exact (scalar_exact_board_known_ram_schedule_is_covered
    s0 (board_memory sys0) inputs boundaries sf memf Hschedule).
Qed.
End KnownRamSchedules.
