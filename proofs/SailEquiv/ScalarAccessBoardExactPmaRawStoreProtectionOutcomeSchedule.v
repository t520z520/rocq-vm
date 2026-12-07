(** * Replay finite RAM schedules with observed singleton STORE protection traps *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus SailScalarPhysicalBus
  SeqMacroOutcome BoundaryOutcomeAgreement MemComposition MacroSchedule
  ScalarAccessPointerMask ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessSourceGeometry ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardExactPmaReachableSingletonStoreProtection
  ScalarAccessBoardExactPmaRawRamOutcomeSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section StoreProtectionSchedule.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_singleton_store_protection_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists w (imm : bv 12) rs1 rs2 tlb ic fetch_txns walk pa retained_tlb cause address,
      let raw := encode_store w imm rs1 rs2 in
      let cs := hart_csr h in
      let priv := hart_priv h in
      let va := bv_add (read_xreg h rs1) (sext64 imm) in
      let ram := sys_ram sys in
      hart_wait h = false /\
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step bus fetch_txns ram ram /\
      scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccStore)) va w =
        [(va, width_bytes w)] /\
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa retained_tlb) /\
      bus_txns_step bus walk ram ram /\
      (pma_check_range cfg pa (width_bytes_Z w) AccStore false false = None \/
       sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true) /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause address).

Theorem scalar_exact_board_observed_singleton_store_protection_is_framed i s mem :
  scalar_exact_board_observed_singleton_store_protection_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit) sys h waiting final final_mem trace Hmem Hinvariant Hpmm Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (w & imm & rs1 & rs2 & tlb & ic & fetch_txns & walk & pa & retained_tlb & cause & address &
      Hwait & Hfetch & Hfetch_bus & Hplan & Htranslation & Hwalk & Hroute & Hobserve).
  subst mem. rewrite Hexit, Htick in Hrun. rewrite Hexit in Hobserve.
  destruct (scalar_exact_board_reachable_singleton_store_protection_trap initial_ram disk sectors
    sys h s (input_step_no i) w imm rs1 rs2 fetch_txns tlb ic waiting final final_mem trace cause address
    Hinvariant Hwait Hpmm Hfetch Hfetch_bus Hplan Hrun Hobserve)
    as (fetched & t_fetch & fault_priv & context & fault_pc & executed & t_virtual & _ & _ & _ &
      [(pa' & tlb' & walked & translated & trapped & sys' & _ & _ & _ & _ & _ & _ & Hmemory & _ & _ & _ &
        Hsource & Hclock & Hnext & Hcontrols) |
       [(exc & rejected & Hfault & Hrejected & _) |
        (pa' & tlb' & routed & translated & t_translate & attrs & Hsuccess & Hserved & Haccepted & Houtside & _)]]).
  - exists sys', trapped, cause, address, (fetch_txns ++ walked).
    split; [exact Hmemory|]. constructor; try assumption.
    now rewrite Hexit.
  - destruct (scalar_source_direct_translation_ram_deterministic _ _ (sys_ram sys) cfg (hart_csr h)
      tlb (hart_priv h) AccStore _ walk (TransOk pa retained_tlb) rejected (TransFault exc)
      Htranslation Hfault Hwalk Hrejected) as (_ & Hsame).
    discriminate Hsame.
  - destruct (scalar_source_direct_translation_ram_deterministic _ _ (sys_ram sys) cfg (hart_csr h)
      tlb (hart_priv h) AccStore _ walk (TransOk pa retained_tlb) routed (TransOk pa' tlb')
      Htranslation Hsuccess Hwalk Hserved) as (_ & Hsame).
    assert (Hpa : pa' = pa) by congruence. subst pa'.
    change (pma_check_range cfg pa (width_bytes_Z w) AccStore false false = Some attrs) in Haccepted.
    change (sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = false)
      in Houtside.
    destruct Hroute as [Hdenied|Hram].
    + rewrite Hdenied in Haccepted. discriminate Haccepted.
    + rewrite Hram in Houtside. discriminate Houtside.
Qed.

Definition scalar_exact_board_ram_outcome_schedule_with_store_protection_input i s mem : Prop :=
  scalar_exact_board_raw_ram_outcome_schedule_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_singleton_store_protection_input i s mem.

Theorem scalar_exact_board_ram_outcome_schedule_with_store_protection_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_ram_outcome_schedule_with_store_protection_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm [Hraw | Hprotection] Hrun.
  - exact (scalar_exact_board_raw_ram_outcome_schedule_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hraw Hrun).
  - apply (scalar_exact_board_raw_ram_outcome_schedule_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hrun].
    right. now apply scalar_exact_board_observed_singleton_store_protection_is_framed.
Qed.

Theorem scalar_exact_board_replay_ram_outcome_schedule_with_store_protection_from_reset
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_ram_outcome_schedule_with_store_protection_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_ram_outcome_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  exact (scalar_exact_board_replay_ram_outcome_schedule_from_reset initial_ram disk sectors
    scalar_exact_board_ram_outcome_schedule_with_store_protection_input inputs boundaries sf memf
    scalar_exact_board_ram_outcome_schedule_with_store_protection_matcher Hschedule).
Qed.
End StoreProtectionSchedule.
