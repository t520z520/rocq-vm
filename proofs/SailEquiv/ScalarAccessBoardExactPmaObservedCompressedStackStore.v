(** * Recover a served C.SWSP or C.SDSP fetch from the actual typed retirement *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull
  ScalarAccessPointerMask ScalarAccessRamStoreICacheValues ScalarAccessBoardControls
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaRetiredFetchWitness ScalarAccessRvcStackWordMemoryDecode
  ScalarAccessRvcStackDoublewordMemoryDecode
  ScalarAccessBoardExactPmaCompressedStackStoreRetirement.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_aligned_compressed_stack_store_route sys h (half : word16) tlb1 ic1 : Prop :=
  let wide := bv_bit half 13 in
  let w := if wide then W8 else W4 in
  let imm := if wide then bv_zero_extend 12 (rvc_stack_doubleword_memory_offset true half)
    else bv_zero_extend 12 (rvc_stack_word_memory_offset true half) in
  let va := bv_add (read_xreg h rvc_x2) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let bytes := word_to_le_bytes w (read_xreg h (bv_extract 2 5 half)) in
  bv_extract 0 2 half = Z_to_bv 2 2 /\
  bv_extract 13 3 half = Z_to_bv 3 (if wide then 7 else 6) /\
  is_aligned va w = true /\
  (forall pa walk tlb2,
    translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransOk pa tlb2) ->
    bus_txns_step bus walk (sys_ram sys) (sys_ram sys) ->
    0x80000000 <= bv_unsigned pa /\
    Forall (scalar_ram_store_txn_icache_compatible ic1)
      (scalar_drain_txns (sbuf_enqueue_bytes_aux pa bytes))).

Theorem scalar_exact_board_reachable_observed_compressed_stack_store_retires `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace :
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let typed := fun info : ST.instr_info =>
    sail_macro_observation handle step_no false initial s mem waiting trace
      (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) in
  let eff := effective_priv (hart_csr h) (hart_priv h) AccStore in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  (forall info, typed info ->
    ST.instr_info_compressed info = true /\
    forall half fetch_txns tlb1 ic1,
      ST.instr_info_instbits info = bv_zero_extend 32 half ->
      fetch_instr_direct cfg h fetch_txns
        (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1) ->
      bus_txns_step bus fetch_txns ram ram ->
      scalar_exact_board_aligned_compressed_stack_store_route sys h half tlb1 ic1) ->
  exists info half fetch_txns tlb1 ic1 pa walk retired,
    let wide := bv_bit half 13 in
    let w := if wide then W8 else W4 in
    let rs2 := bv_extract 2 5 half in
    let imm := if wide then bv_zero_extend 12 (rvc_stack_doubleword_memory_offset true half)
      else bv_zero_extend 12 (rvc_stack_word_memory_offset true half) in
    let decoded := I_Store w rvc_x2 rs2 (sext64 imm) in
    let bytes := word_to_le_bytes w (read_xreg h rs2) in
    let drain := scalar_drain_txns (sbuf_enqueue_bytes_aux pa bytes) in
    let final_ram := mem_write_bytes ram pa bytes in
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys final_ram) in
    typed info /\ ST.instr_info_compressed info = true /\
    ST.instr_info_instbits info = bv_zero_extend 32 half /\
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (Some decoded) tlb1 ic1) /\
    hart_pc retired = bv_add_Z (hart_pc h) 2 /\ hart_icache retired = ic1 /\
    bus_txns_step bus drain ram final_ram /\
    Forall (scalar_ram_store_txn_icache_compatible ic1) drain /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation HRetired ((fetch_txns ++ walk) ++ drain)) retired final_ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final retired final /\
    waiting = false /\ final_mem = mkSailPhysicalMemory (sys_rom sys) final_ram /\
    scalar_board_controls_preserved s final /\
    (scalar_pmm_disabled s PrivM -> scalar_pmm_disabled final PrivM).
Proof.
  intros ram mem initial typed eff Hinvariant Hpmm_m Hmacro Hretired Hpolicy.
  destruct (scalar_exact_board_reachable_observed_retirement_fetch_bits
    initial_ram disk sectors sys h s step_no waiting final final_mem trace Hinvariant Hmacro Hretired)
    as (_ & info & fetch_txns & tlb1 & ic1 & fetched & t_fetch & Htyped & _ & Hkind).
  destruct (Hpolicy info Htyped) as (Hcompressed & Hroute).
  destruct Hkind as [(raw & Hbase & _ & _) | (half & _ & Hword & Hmatch)];
    [congruence|].
  pose proof Hmatch as (Hsource_fetch & Hfetch_bus & _).
  destruct (Hroute half fetch_txns tlb1 ic1 Hword Hsource_fetch Hfetch_bus)
    as (Hq & Hf & Haligned & Hphysical).
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & _ & _ & _ & _ & Hpmm).
  destruct (scalar_exact_board_aligned_compressed_stack_store_retirement_reflects
    initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace (bv_bit half 13) Hinvariant Hq Hf Hmatch Hpaging Hsatp Hstatus
    (Hpmm eff Hpmm_m) Hlegal Haligned
    (fun pa walk tlb2 Ht Hw => proj1 (Hphysical pa walk tlb2 Ht Hw))
    (fun pa walk tlb2 Ht Hw => proj2 (Hphysical pa walk tlb2 Ht Hw))
    Hmacro Hretired)
    as (pa & tlb2 & walk & translated & t_active & Hsource & _ & Hdrain & Hcompatible &
      Hlabel & Hwaiting & Hmemory & _ & Hclocked & Hexact & Hcontrols & Hfinal_pmm).
  set (w := if bv_bit half 13 then W8 else W4).
  set (bytes := word_to_le_bytes w (read_xreg h (bv_extract 2 5 half))).
  set (buffer := sbuf_enqueue_bytes_aux pa bytes).
  set (retired := set_sbuf (retire_to (set_sbuf (set_icache (set_tlb h tlb2) ic1) buffer)
    (bv_add_Z (hart_pc h) 2)) []).
  assert (Hpc : hart_pc retired = bv_add_Z (hart_pc h) 2) by reflexivity.
  assert (Hic : hart_icache retired = ic1) by reflexivity.
  exists info, half, fetch_txns, tlb1, ic1, pa, walk, retired.
  refine (conj Htyped (conj Hcompressed (conj Hword (conj _ (conj Hpc
    (conj Hic (conj Hdrain (conj Hcompatible (conj Hlabel (conj Hclocked (conj Hexact
      (conj Hwaiting (conj Hmemory (conj Hcontrols Hfinal_pmm)))))))))))))).
  exact Hsource.
Qed.
