(** * Close the exact board boundary of an observed retired split LOAD *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PCBridge ClockBridge
  IrqEquivUpdateFull ScalarAccessPointerMask ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaFetch ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaSplitLoadExecutionReflect ScalarAccessBoardExactPmaSplitLoadBoardFinish
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  BoundaryOutcomeAgreement SeqMacroOutcome MemComposition.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_observed_split_load_reflects `{FloatOps}
    sys h s step_no w (signed : bool) (imm : bv 12) rs rd
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := encode_load w signed imm rs rd in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let width := width_bytes_Z w in
  let room := 4096 - bv_unsigned va mod 4096 in
  let second := width - room in
  let va_high := @add_vec_int 64 va room in
  (w = W8 -> signed = true) ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  translation_active cs eff = true ->
  room < width ->
  scalar_exact_board_split_load_ram_permissions (set_tlb h tlb1) entry rom ram va w room ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  exists pa_low pa_high mid_tlb tlb2 walk_low reads_low walk_high reads_high,
    let bytes := mem_read_bytes ram pa_low (Z.to_nat room) ++ mem_read_bytes ram pa_high (Z.to_nat second) in
    let value := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
    let data_txns := (walk_low ++ reads_low) ++ (walk_high ++ reads_high) in
    let h_read := set_icache (set_tlb h tlb2) ic1 in
    let retired := retire_to (write_xreg h_read rd value) (bv_add_Z (hart_pc h) 4) in
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
    translate_addr_direct cfg cs tlb1 priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
    translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransOk pa_high tlb2) /\
    Forall scalar_ram_load_store_success data_txns /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired ram /\
    R_hart retired final /\
    R_scalar_direct_translation_cache tlb2 final /\
    waiting = false /\ final_mem = mem /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw entry width room second va_high
    Hwidth Hboundary Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm Hpaged Hcross Hphysical
    Hrun Hobserved.
  destruct (scalar_exact_board_split_load_board_finish_reflects sys h s step_no w signed imm rs rd
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace Hwidth Hboundary Hwait Hnone
    Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm Hpaged Hcross Hphysical Hrun)
    as [Hretired | (fault_priv & context & fault_pc & executed & t_exec & _ & Hfault)].
  - exact Hretired.
  - pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _
      Hrun Hobserved Hfault) as Himpossible.
    discriminate Himpossible.
Qed.
