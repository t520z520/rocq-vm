(** * The reachable split LOAD range trap needs one low-fragment route guard *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge MemComposition IrqEquivUpdateFull
  SeqMacroOutcome BoundaryOutcomeAgreement ScalarAccessBoardControls ScalarAccessBoardClockSchedule
  ScalarAccessBoardTraceRegisterFrame ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaFragmentRouteFromRamBase ScalarAccessBoardExactPmaReachableSplitLoadRangeTrap.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_reachable_split_load_range_trap_from_low_ram_base `{FloatOps}
    initial_ram disk sectors sys h s step_no w (signed : bool) (imm : bv 12) (rs rd : reg_id)
    first fetch_txns tlb ic waiting final final_mem trace cause trap_address :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := encode_load w signed imm rs rd in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let lo := Z.to_nat first in
  let hi := Z.to_nat second in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  (w = W8 -> signed = true) ->
  fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus fetch_txns ram ram ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  (forall pa_low mid_tlb walk_low reads_low,
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) ->
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, lo)]
      (walk_low ++ reads_low) (LoadOk (mem_read_bytes ram pa_low lo) mid_tlb) ->
    bus_txns_step bus (walk_low ++ reads_low) ram ram ->
    forall pa walk tlb',
    translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa second AccLoad false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa hi = true) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  exists fetched t_fetch exc data_tlb data_txns trapped sys',
    cause = exception_code exc /\
    scalar_exact_board_fetch_match h sampled rom ram fetch_txns
      (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, lo); (va_high, hi)] data_txns
      (LoadFault exc trap_address data_tlb) /\
    bus_txns_step bus data_txns ram ram /\
    hart_tlb trapped = data_tlb /\ hart_icache trapped = ic /\
    sys_ram sys' = ram /\ final_mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns)) trapped ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' trapped final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' trapped final /\
    (Forall (sail_event_preserves_register (ST.R_bitvector_64 ST.mseccfg)) trace ->
     scalar_board_controls_preserved s final).
Proof.
  intros irqs mtime rom ram mem cs priv eff va raw width second va_high lo hi sampled
    Hinvariant Hwait Hwidth Hfetch Hfetch_bus Hbounds Hsplit Hactive Hbase_low Hroute_high
    Hactual Hobs.
  assert (Hlo_nat : Z.of_nat lo = first) by (unfold lo; apply Z2Nat.id; lia).
  assert (Hlo : (0 < lo)%nat).
  { apply Nat2Z.inj_lt. rewrite Hlo_nat. lia. }
  assert (Hroute_low : forall pa walk tlb',
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa first AccLoad false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa lo = true).
  { intros pa walk tlb' Htrans Hwalk.
    rewrite <- Hlo_nat.
    exact (scalar_exact_board_fragment_route_from_ram_base 0x80000000 0 pa lo AccLoad false false
      Hlo (Hbase_low pa walk tlb' Htrans Hwalk)). }
  exact (scalar_exact_board_reachable_split_load_range_trap
    initial_ram disk sectors sys h s step_no w signed imm rs rd first fetch_txns tlb ic
    waiting final final_mem trace cause trap_address Hinvariant Hwait Hwidth Hfetch Hfetch_bus
    Hbounds Hsplit Hactive Hbase_low Hroute_low Hroute_high Hactual Hobs).
Qed.
