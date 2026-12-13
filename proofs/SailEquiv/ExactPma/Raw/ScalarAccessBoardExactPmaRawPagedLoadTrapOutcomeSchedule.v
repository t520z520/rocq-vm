(** * Replay finite RAM schedules with observed paged LOAD traps *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus SailScalarPhysicalBus
  SeqMacroOutcome BoundaryOutcomeAgreement MemComposition MacroSchedule
  ScalarAccessPointerMask ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardTraceRegisterFrame
  ScalarAccessBoardExactPmaReachablePagedSingletonLoadTrap ScalarAccessBoardExactPmaReachablePagedAlignedLoadTrap
  ScalarAccessBoardExactPmaReachableSplitLoadRangeTrap ScalarAccessBoardControls ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaRawRamOutcomeSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section PagedLoadTrapSchedule.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_served_load_fragment_route cs priv ram tlb va width : Prop :=
  forall pa walk tlb',
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa width AccLoad false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat width) = true.

Definition scalar_exact_board_observed_paged_load_trap_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists w signed (imm : bv 12) rs rd tlb ic fetch_txns cause address,
      let raw := encode_load w signed imm rs rd in
      let cs := hart_csr h in
      let priv := hart_priv h in
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      let width := width_bytes_Z w in
      let ram := sys_ram sys in
      hart_wait h = false /\
      (w = W8 -> signed = true) /\
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step bus fetch_txns ram ram /\
      translation_active cs (effective_priv cs priv AccLoad) = true /\
      Forall (sail_event_preserves_register (ST.R_bitvector_64 ST.mseccfg)) trace /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause address) /\
      (((is_aligned va w = true \/
          (is_aligned va w = false /\ scalar_virtual_ranges true va w = [(va, width_bytes w)])) /\
        scalar_exact_board_served_load_fragment_route cs priv ram tlb va width) \/
       exists first,
        let second := width - first in
        let va_high := @add_vec_int 64 va first in
        let lo := Z.to_nat first in
        0 < first < width /\
        @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) /\
        (forall pa walk tlb',
          translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
          bus_txns_step bus walk ram ram -> 0x80000000 <= bv_unsigned pa) /\
        scalar_exact_board_served_load_fragment_route cs priv ram tlb va first /\
        (forall pa_low mid_tlb walk_low reads_low,
          translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) ->
          scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, lo)]
            (walk_low ++ reads_low) (LoadOk (mem_read_bytes ram pa_low lo) mid_tlb) ->
          bus_txns_step bus (walk_low ++ reads_low) ram ram ->
          scalar_exact_board_served_load_fragment_route cs priv ram mid_tlb va_high second)).

Definition scalar_exact_board_observed_paged_load_trap_from_fragment_routes_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists w signed (imm : bv 12) rs rd tlb ic fetch_txns cause address,
      let raw := encode_load w signed imm rs rd in
      let cs := hart_csr h in
      let priv := hart_priv h in
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      let width := width_bytes_Z w in
      let ram := sys_ram sys in
      hart_wait h = false /\
      (w = W8 -> signed = true) /\
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step bus fetch_txns ram ram /\
      translation_active cs (effective_priv cs priv AccLoad) = true /\
      Forall (sail_event_preserves_register (ST.R_bitvector_64 ST.mseccfg)) trace /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause address) /\
      (((is_aligned va w = true \/
          (is_aligned va w = false /\ scalar_virtual_ranges true va w = [(va, width_bytes w)])) /\
        scalar_exact_board_served_load_fragment_route cs priv ram tlb va width) \/
       exists first,
        let second := width - first in
        let va_high := @add_vec_int 64 va first in
        let lo := Z.to_nat first in
        0 < first < width /\
        @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) /\
        scalar_exact_board_served_load_fragment_route cs priv ram tlb va first /\
        (forall pa_low mid_tlb walk_low reads_low,
          translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) ->
          scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, lo)]
            (walk_low ++ reads_low) (LoadOk (mem_read_bytes ram pa_low lo) mid_tlb) ->
          bus_txns_step bus (walk_low ++ reads_low) ram ram ->
          scalar_exact_board_served_load_fragment_route cs priv ram mid_tlb va_high second)).

Theorem scalar_exact_board_observed_paged_load_trap_from_fragment_routes_is_framed i s mem :
  scalar_exact_board_observed_paged_load_trap_from_fragment_routes_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit) sys h waiting final final_mem trace Hmem Hinvariant _ Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (w & signed & imm & rs & rd & tlb & ic & fetch_txns & cause & address & Hwait & Hwidth &
      Hfetch & Hfetch_bus & Hactive & Hframe & Hobserve & Hshape).
  subst mem. rewrite Hexit, Htick in Hrun. rewrite Hexit in Hobserve.
  assert (Hreplay : exists data_txns trapped sys',
    final_mem = board_memory sys' /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation (HTrap false cause address) (fetch_txns ++ data_txns)) trapped (sys_ram sys') /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' trapped final /\
    boundary sys' trapped final /\ scalar_board_controls_preserved s final).
  { destruct Hshape as [(Hsingle & Hroute) | (first & Hbounds & Hsplit & Hlow & Hhigh)].
    - assert (Hwidth_nat : Z.to_nat (width_bytes_Z w) = width_bytes w) by (destruct w; reflexivity).
      unfold scalar_exact_board_served_load_fragment_route in Hroute. rewrite Hwidth_nat in Hroute.
      destruct Hsingle as [Halign | (Hmisalign & Hplan)].
      + destruct (scalar_exact_board_reachable_paged_aligned_load_trap_from_source_fetch
          initial_ram disk sectors sys h s (input_step_no i) w signed imm rs rd tlb ic fetch_txns
          waiting final final_mem trace cause address Hwait Hwidth Hinvariant Hfetch Hfetch_bus Halign
          Hactive Hroute Hrun Hobserve)
          as (exc & data_txns_tlb & data_txns & trapped & sys' & _ & _ & _ & _ & Hram & Hmemory &
            Hsource & Hclock & Hnext & Hcontrols).
        exists data_txns, trapped, sys'. split; [exact Hmemory|]. rewrite Hram.
        exact (conj Hsource (conj Hclock (conj Hnext (Hcontrols Hframe)))).
      + destruct (scalar_exact_board_reachable_paged_misaligned_singleton_load_trap_from_source_fetch
          initial_ram disk sectors sys h s (input_step_no i) w signed imm rs rd tlb ic fetch_txns
          waiting final final_mem trace cause address Hinvariant Hwait Hwidth Hfetch Hfetch_bus Hmisalign
          Hactive Hplan Hroute Hrun Hobserve)
          as (exc & data_tlb & data_txns & trapped & sys' & _ & _ & _ & _ & Hram & Hmemory &
            Hsource & Hclock & Hnext & Hcontrols).
        exists data_txns, trapped, sys'. split; [exact Hmemory|]. rewrite Hram.
        exact (conj Hsource (conj Hclock (conj Hnext (Hcontrols Hframe)))).
    - destruct (scalar_exact_board_reachable_split_load_range_trap_from_fragment_routes initial_ram disk sectors sys h s
        (input_step_no i) w signed imm rs rd first fetch_txns tlb ic waiting final final_mem trace cause address
        Hinvariant Hwait Hwidth Hfetch Hfetch_bus Hbounds Hsplit Hactive Hlow Hhigh Hrun Hobserve)
        as (fetched & t_fetch & exc & data_tlb & data_txns & trapped & sys' & _ & _ & _ & _ & _ & _ &
          Hram & Hmemory & Hsource & Hclock & Hnext & Hcontrols).
      exists data_txns, trapped, sys'. split; [exact Hmemory|]. rewrite Hram.
      exact (conj Hsource (conj Hclock (conj Hnext (Hcontrols Hframe)))). }
  destruct Hreplay as (data_txns & trapped & sys' & Hmemory & Hsource & Hclock & Hnext & Hcontrols).
  exists sys', trapped, cause, address, (fetch_txns ++ data_txns).
  split; [exact Hmemory|]. constructor; try assumption.
  now rewrite Hexit.
Qed.

Lemma scalar_exact_board_observed_paged_load_trap_uses_fragment_routes i s mem :
  scalar_exact_board_observed_paged_load_trap_input i s mem ->
  scalar_exact_board_observed_paged_load_trap_from_fragment_routes_input i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  split; [exact Hexit|]. split; [exact Htick|].
  intros sys h waiting final final_mem trace Hmem Hinvariant Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (w & signed & imm & rs & rd & tlb & ic & fetch_txns & cause & address & Hwait & Hwidth &
      Hfetch & Hfetch_bus & Hactive & Hframe & Hobserve & Hshape).
  exists w, signed, imm, rs, rd, tlb, ic, fetch_txns, cause, address.
  split; [exact Hwait|]. split; [exact Hwidth|]. split; [exact Hfetch|].
  split; [exact Hfetch_bus|]. split; [exact Hactive|]. split; [exact Hframe|].
  split; [exact Hobserve|].
  destruct Hshape as [Hsingle | (first & Hbounds & Hsplit & _ & Hlow & Hhigh)].
  - now left.
  - right. exists first. exact (conj Hbounds (conj Hsplit (conj Hlow Hhigh))).
Qed.

Theorem scalar_exact_board_observed_paged_load_trap_is_framed i s mem :
  scalar_exact_board_observed_paged_load_trap_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intro Hinput.
  apply scalar_exact_board_observed_paged_load_trap_from_fragment_routes_is_framed.
  now apply scalar_exact_board_observed_paged_load_trap_uses_fragment_routes.
Qed.

Definition scalar_exact_board_ram_outcome_schedule_with_paged_load_trap_input i s mem : Prop :=
  scalar_exact_board_raw_ram_outcome_schedule_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_paged_load_trap_input i s mem.

Theorem scalar_exact_board_ram_outcome_schedule_with_paged_load_trap_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_ram_outcome_schedule_with_paged_load_trap_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm [Hraw | Htrap] Hrun.
  - exact (scalar_exact_board_raw_ram_outcome_schedule_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hraw Hrun).
  - apply (scalar_exact_board_raw_ram_outcome_schedule_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hrun].
    right. now apply scalar_exact_board_observed_paged_load_trap_is_framed.
Qed.

Theorem scalar_exact_board_replay_ram_outcome_schedule_with_paged_load_trap_from_reset
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_ram_outcome_schedule_with_paged_load_trap_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_ram_outcome_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  exact (scalar_exact_board_replay_ram_outcome_schedule_from_reset initial_ram disk sectors
    scalar_exact_board_ram_outcome_schedule_with_paged_load_trap_input inputs boundaries sf memf
    scalar_exact_board_ram_outcome_schedule_with_paged_load_trap_matcher Hschedule).
Qed.
Definition scalar_exact_board_ram_outcome_schedule_with_paged_load_fragment_traps_input i s mem : Prop :=
  scalar_exact_board_raw_ram_outcome_schedule_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_paged_load_trap_from_fragment_routes_input i s mem.

Theorem scalar_exact_board_ram_outcome_schedule_with_paged_load_fragment_traps_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_ram_outcome_schedule_with_paged_load_fragment_traps_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm [Hraw | Htrap] Hrun.
  - exact (scalar_exact_board_raw_ram_outcome_schedule_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hraw Hrun).
  - apply (scalar_exact_board_raw_ram_outcome_schedule_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hrun].
    right. now apply scalar_exact_board_observed_paged_load_trap_from_fragment_routes_is_framed.
Qed.

Theorem scalar_exact_board_replay_ram_outcome_schedule_with_paged_load_fragment_traps_from_reset
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_ram_outcome_schedule_with_paged_load_fragment_traps_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_ram_outcome_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  exact (scalar_exact_board_replay_ram_outcome_schedule_from_reset initial_ram disk sectors
    scalar_exact_board_ram_outcome_schedule_with_paged_load_fragment_traps_input inputs boundaries sf memf
    scalar_exact_board_ram_outcome_schedule_with_paged_load_fragment_traps_matcher Hschedule).
Qed.
End PagedLoadTrapSchedule.
