(** * Replay a split STORE trap with a cache guard on the low committed bytes *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  MemComposition ScalarAccessPointerMask ClockBridge PCBridge IrqEquivUpdateFull
  ScalarAccessBoardControls ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaReachableSplitStoreAdmissibleTrap ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaSplitStoreTrapCache ScalarAccessRamStoreICacheValues
  ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad ScalarAccessMisalignedRam.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_exact_board_split_store_low_byte_cache sys h tlb va first bytes ic : Prop :=
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let ram := sys_ram sys in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let len_low := Z.to_nat first in
  forall pa walk tlb',
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa first AccStore false false = Some pma_ram_attrs ->
    scalar_first_denied
      (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa len_low pma_ram_attrs) = None ->
    scalar_icache_write_compatible ic pa (firstn len_low bytes).

Theorem scalar_exact_board_reachable_split_store_trap_from_accepted_ram_routes_with_low_byte_cache `{FloatOps}
    initial_ram disk sectors sys h s step_no w (imm : bv 12) rs1 rs2 first
    fetch_txns tlb ic waiting final final_mem trace cause trap_address :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let raw := encode_store w imm rs1 rs2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat second in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let low_bytes := firstn len_low bytes in
  let payload := scalar_store_payload w (read_xreg h rs2) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  scalar_pmm_disabled s PrivM ->
  fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus fetch_txns ram ram ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) ->
  translation_active cs eff = true ->
  scalar_exact_board_split_store_accepted_routes_are_ram sys h tlb va first width bytes ->
  scalar_exact_board_split_store_low_byte_cache sys h tlb va first bytes ic ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  exists fetched t_fetch fault_priv context fault_pc executed t_virtual,
    let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
    scalar_exact_board_fetch_match h sampled rom ram fetch_txns
      (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch /\
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) width payload
        (ST.Store ST.Data) false false false)
      (entry, mem) (Values.Err (ST.Trap (fault_priv, context, fault_pc))) executed t_virtual /\
    sail_exception_outcome context = HTrap false cause trap_address /\
    exists exc retained_tlb data_txns final_ram trapped sys',
      cause = exception_code exc /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes data_txns
        (StoreFault exc trap_address [] retained_tlb) /\
      bus_txns_step bus data_txns ram final_ram /\
      waiting = false /\
      final_mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
      sys_ram sys' = final_ram /\ hart_icache trapped = ic /\ hart_tlb trapped = retained_tlb /\
      hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) bus h ram
        (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns)) trapped final_ram /\
      scalar_board_clocked_macro_execution board step_no sys h s sys' trapped final /\
      scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' trapped final /\
      scalar_board_controls_preserved s final.
Proof.
  intros board cfg handle rom ram mem bus raw cs priv eff va width second va_high len_low len_high
    bytes low_bytes payload sampled Hinvariant Hwait Hmachine Hsource_fetch Hfetch_bus
    Hbounds Hsplit Hactive Hram Hcompatible Hrun Hobserve.
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hplan).
  fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
  assert (Hsecond : (0 <? width - first) = true) by (apply Z.ltb_lt; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hmisalign : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate Hplan. }
  assert (Hdata_plan : scalar_virtual_ranges (translation_active cs eff) va w =
    [(va, len_low); (va_high, len_high)]).
  { rewrite Hactive. exact Hplan. }
  refine (scalar_exact_board_reachable_split_store_admissible_trap_from_accepted_ram_routes
    initial_ram disk sectors sys h s step_no w imm rs1 rs2 first fetch_txns tlb ic waiting final final_mem trace
    cause trap_address Hinvariant Hwait Hmachine Hsource_fetch Hfetch_bus Hbounds Hsplit Hactive Hram
    _ Hrun Hobserve).
  intros exc retained_tlb data_txns trapped final_ram Hstore _ Hbus Hcache.
  pose proof (proj1 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv [] tlb va w
    bytes data_txns (StoreFault exc trap_address [] retained_tlb) eq_refl Hmisalign)
    Hstore) as Hranges.
  pose proof (eq_rect _ (fun ranges =>
    scalar_write_ranges translate_addr_direct cfg cs priv [] tlb ranges bytes data_txns
      (StoreFault exc trap_address [] retained_tlb))
     Hranges _ Hdata_plan) as Hsplit_ranges.
  exact (scalar_exact_board_split_store_fault_preserves_icache_from_low_bytes
    sys h tlb va first width bytes data_txns exc trap_address [] retained_tlb final_ram ic
    Hbounds Hram Hcompatible Hsplit_ranges Hbus Hcache).
Qed.

Theorem scalar_exact_board_reachable_split_store_admissible_trap_with_low_byte_cache `{FloatOps}
    initial_ram disk sectors sys h s step_no w (imm : bv 12) rs1 rs2 first
    fetch_txns tlb ic waiting final final_mem trace cause trap_address :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let raw := encode_store w imm rs1 rs2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat second in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let low_bytes := firstn len_low bytes in
  let payload := scalar_store_payload w (read_xreg h rs2) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  scalar_pmm_disabled s PrivM ->
  fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus fetch_txns ram ram ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) ->
  translation_active cs eff = true ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  scalar_exact_board_split_store_accepted_routes_are_ram sys h tlb va first width bytes ->
  scalar_exact_board_split_store_low_byte_cache sys h tlb va first bytes ic ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  exists fetched t_fetch fault_priv context fault_pc executed t_virtual,
    let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
    scalar_exact_board_fetch_match h sampled rom ram fetch_txns
      (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch /\
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) width payload
        (ST.Store ST.Data) false false false)
      (entry, mem) (Values.Err (ST.Trap (fault_priv, context, fault_pc))) executed t_virtual /\
    sail_exception_outcome context = HTrap false cause trap_address /\
    exists exc retained_tlb data_txns final_ram trapped sys',
      cause = exception_code exc /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes data_txns
        (StoreFault exc trap_address [] retained_tlb) /\
      bus_txns_step bus data_txns ram final_ram /\
      waiting = false /\
      final_mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
      sys_ram sys' = final_ram /\ hart_icache trapped = ic /\ hart_tlb trapped = retained_tlb /\
      hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) bus h ram
        (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns)) trapped final_ram /\
      scalar_board_clocked_macro_execution board step_no sys h s sys' trapped final /\
      scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' trapped final /\
      scalar_board_controls_preserved s final.
Proof.
  intros board cfg handle rom ram mem bus raw cs priv eff va width second va_high len_low len_high
    bytes low_bytes payload sampled Hinvariant Hwait Hmachine Hsource_fetch Hfetch_bus
    Hbounds Hsplit Hactive _ Hram Hcache Hrun Hobserve.
  exact (scalar_exact_board_reachable_split_store_trap_from_accepted_ram_routes_with_low_byte_cache
    initial_ram disk sectors sys h s step_no w imm rs1 rs2 first fetch_txns tlb ic waiting final final_mem trace
    cause trap_address Hinvariant Hwait Hmachine Hsource_fetch Hfetch_bus Hbounds Hsplit Hactive Hram
    Hcache Hrun Hobserve).
Qed.
