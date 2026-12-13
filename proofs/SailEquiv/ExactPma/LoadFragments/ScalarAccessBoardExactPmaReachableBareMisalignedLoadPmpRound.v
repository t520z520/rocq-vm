(** * Reachable Bare misaligned LOAD PMP fault replay and next boundary *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus MemComposition SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessBoardExactPmaBoundary ScalarAccessPointerMask ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessRawLoadStoreEncoding RamChunks
  ScalarAccessBoardExactPmaReachableBareMisalignedLoadProtectionPmpControls
  ScalarAccessBoardExactPmaBareLoadDenialRound ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaRamRoundInvariant
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessSourceRamTrace
  ScalarAccessBoardClockSchedule ScalarAccessBoardControls ClockBridge IrqEquivUpdateFull.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.

(** The actual observed PMP fault identifies the same first denied byte as
    the source range replay. The source macro consumes the served fetch and
    data traces, commits the trap, and reaches the next exact boundary. *)
Theorem scalar_exact_board_reachable_bare_misaligned_load_pmp_round_from_source_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no w (signed : bool) (imm : bv 12) rs rd
    tlb ic fetch_bus fetched t_fetch fault actual_final actual_mem actual_trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  (w = W8 -> signed = true) ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    (sys_rom sys) (sys_ram sys) fetch_bus
    (FetchOk 4 (encode_load w signed imm rs rd)
      (decode32 (encode_load w signed imm rs rd)) tlb ic)
    (ST.F_Base (encode_load w signed imm rs rd)) tlb fetched t_fetch ->
  scalar_pmm_disabled s PrivM ->
  is_aligned va w = false ->
  translation_active cs eff = false ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) va (width_bytes w) = true ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad va (width_bytes w) pma_ram_attrs) = Some fault ->
  sail_macro_step handle step_no false (fun _ => true) s
    (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) false actual_final actual_mem actual_trace ->
  sail_macro_observes_hart_outcome handle step_no false s
    (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) false actual_trace
    (HTrap false (exception_code ExcLoadAccessFault) fault) ->
  exists data_bus final trace sys_final htrap (reads : list BusTxn) prefix_len,
    Forall scalar_ram_load_store_success data_bus /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) fault)
        (fetch_bus ++ data_bus)) htrap (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true) s
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) false final
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) trace /\
    sail_macro_observes_hart_outcome handle step_no false s
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) false trace
      (HTrap false (exception_code ExcLoadAccessFault) fault) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w reads
      (LoadFault ExcLoadAccessFault fault tlb) /\
    bus_txns_step bus reads (sys_ram sys) (sys_ram sys) /\
    Forall scalar_ram_load_store_success reads /\
    flat_map data_read_bytes reads = addressed_bytes va (mem_read_bytes (sys_ram sys) va prefix_len) /\
    (prefix_len <= width_bytes w)%nat /\
    actual_final = final /\
    actual_mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) /\
    actual_trace = trace /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final htrap final /\
    scalar_board_controls_preserved s final.
Proof.
  intros cs priv eff va Hinvariant Hwait Hwidth Hmatch Hmachine Hmisaligned Hbare
    Hrange Hdenied Hactual Hobserve.
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Hpc_even & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { exact (Hpmm eff (fun _ => Hmachine)). }
  pose proof Hmatch as Hfetch_parts.
  unfold scalar_exact_board_fetch_match in Hfetch_parts.
  destruct Hfetch_parts as (Hfetch_direct & Hfetch_bus & _ & _ & Hfetch_hart & Hcache & Hfetch_frame).
  pose proof (scalar_exact_board_fetch_trace_success h (sys_ram sys) fetch_bus _ Hfetch_direct Hfetch_bus)
    as Hfetch_ok.
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no false
    actual_final actual_mem actual_trace (exception_code ExcLoadAccessFault) fault
    Hboundary Hwait Hactual Hobserve) as Hnone.
  assert (Hroute : scalar_exact_board_bare_load_denial_route cfg cs eff va w fault).
  { right. exact (conj Hrange Hdenied). }
  destruct (scalar_exact_board_reachable_bare_misaligned_load_pmp_controls_from_source_fetch
    initial_ram disk sectors sys h s step_no w signed imm rs rd tlb ic fetch_bus fetched t_fetch
    fault actual_final actual_mem actual_trace (conj Hreach (conj Hcoherent Hboundary))
    Hwait Hwidth Hmatch Hmachine Hmisaligned Hbare Hrange Hdenied Hactual Hobserve)
    as (reads & prefix_len & Hload & Hreads_bus & Hreads_ok & Hbytes & Hprefix & Hcontrols).
  destruct (scalar_exact_board_bare_load_denial_from_fetch sys h s step_no w signed imm rs rd
    tlb ic fault fetch_bus fetched t_fetch Hwidth Hboundary Hwait Hnone Hfetch_ok Hmatch
    Hpaging Hsatp Hstatus Hlegal Heffective_pmm Hmisaligned Hbare Hroute Hepc Hsd
    (fun _ => Hstatus_bits) (Hvec (exception_code ExcLoadAccessFault)))
    as (data_bus & final & trace & Hdata_ok & Hsource_macro & Hsail_step & Hsail_observes
      & Hclocked & Hexact).
  set (htrap := apply_trap (set_icache (set_tlb h tlb) ic)
    false (exception_code ExcLoadAccessFault) fault).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hsail_step)
    as (_ & Hend & Hmemory & Htrace).
  unfold scalar_exact_board_fetch_match in Hmatch.
  destruct Hmatch as (Hfetch_direct' & Hfetch_bus' & _ & _ & _ & _ & _).
  assert (Hic : hart_icache htrap = ic).
  { unfold htrap, apply_trap, take_trap. cbn beta zeta. destruct (negb _ && _)%bool; reflexivity. }
  assert (Hram : sys_ram sys_final = sys_ram sys) by reflexivity.
  assert (Hinvariant' : scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s).
  { split; [exact Hreach|]. split; assumption. }
  pose proof (scalar_exact_board_reachable_ram_round_invariant initial_ram disk sectors
    sys h s step_no sys_final htrap final (sys_ram sys) fetch_bus data_bus 4
    (encode_load w signed imm rs rd) (decode32 (encode_load w signed imm rs rd)) tlb ic
    (HTrap false (exception_code ExcLoadAccessFault) fault) Hinvariant' Hfetch_direct' Hfetch_bus'
    Hsource_macro Hic Hram (fun _ Hcoh => Hcoh) Hclocked Hexact) as Hnext.
  subst actual_final actual_mem actual_trace.
  exists data_bus, final, trace, sys_final, htrap, reads, prefix_len.
  split; [exact Hdata_ok|].
  split; [exact Hsource_macro|].
  split; [exact Hsail_step|].
  split; [exact Hsail_observes|].
  split; [exact Hclocked|].
  split; [exact Hexact|].
  split; [exact Hload|].
  split; [exact Hreads_bus|].
  split; [exact Hreads_ok|].
  split; [exact Hbytes|].
  split; [exact Hprefix|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [exact Hnext|].
  exact Hcontrols.
Qed.
