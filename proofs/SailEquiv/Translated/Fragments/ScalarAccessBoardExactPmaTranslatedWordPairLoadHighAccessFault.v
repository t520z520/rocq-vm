(** * Paged W8 load with a successful low word and a high access fault *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv MemComposition ScalarAccessVirtualRead
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge ScalarAccessTrapHandler
  ScalarAccessVirtualRamReadSplit RamChunks
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_word_pair_load_high_access_fault
    va pa_low second cs priv tlb tlb_mid tlb' trace_low trace_high target
    sys sys_mid sys_high s mid high ai (payload_low : mword 32) tpage tlow thigh :
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let mem_mid := mkSailPhysicalMemory (sys_rom sys_mid) (sys_ram sys_mid) in
  let mem_high := mkSailPhysicalMemory (sys_rom sys_high) (sys_ram sys_high) in
  let high_va := fst second in
  let data_trace := trace_low ++ trace_high in
  let trap := ST.Trap (ST.register_lookup sail_priv_reg high,
    scalar_fault_context true false target (Sail.zeros' 5), sail_pc high) in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, 4%nat)]
    trace_low (LoadOk (word_to_le_bytes W4 (bv_zero_extend 64 payload_low)) tlb_mid) ->
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid [second]
    trace_high (LoadFault ExcLoadAccessFault target tlb') ->
  bus_txns_step bus trace_low sys sys_mid ->
  bus_txns_step bus trace_high sys_mid sys_high ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) tpage ->
  sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) 4 (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (ST.Physaddr pa_low, payload_low)) (mid, mem_mid) tlow ->
  sail_run handle (Sail.translate_and_read_value (ST.Virtaddr high_va) 4 (ST.Load ST.Data) ai false false false)
    (mid, mem_mid) (Values.Err trap) (high, mem_high) thigh ->
  exists trace,
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) 8 (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err trap) (high, mem_high) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 data_trace
      (LoadFault ExcLoadAccessFault target tlb') /\
    bus_txns_step bus data_trace sys sys_high.
Proof.
  intros eff mem mem_mid mem_high high_va data_trace trap
    Hmis Hactive Hplan Hsource_low Hsource_high Hroute_low Hroute_high Hpage Hlow Hhigh.
  assert (Hsource : load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 data_trace
      (LoadFault ExcLoadAccessFault target tlb')).
  { unfold load_scalar_using. rewrite Hmis.
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va W8) data_trace
      (LoadFault ExcLoadAccessFault target tlb')).
    rewrite Hactive, Hplan.
    exact (ScalarAccessVirtualRamReadSplit.scalar_read_ranges_cons_success translate_addr_direct cfg cs priv [] tlb tlb_mid va 4%nat
      trace_low (word_to_le_bytes W4 (bv_zero_extend 64 payload_low)) [second]
      trace_high (LoadFault ExcLoadAccessFault target tlb') Hsource_low Hsource_high). }
  assert (Hroute : bus_txns_step bus data_trace sys sys_high).
  { unfold data_trace. eapply bus_txns_step_append; [exact Hroute_low|exact Hroute_high]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists trace, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) trace).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hpre as [tpre Hpre].
  exists (tpre ++ tpage ++ tlow ++ thigh).
  split.
  - exact (sail_clint_translated_first_word_read_high_fault handle
      ltac:(intros T e [regs ram]; reflexivity) va second ai (ST.Physaddr pa_low) payload_low
      (s, mem) (mid, mem_mid) (high, mem_high) current trap tpre tpage tlow thigh
      Hplan Hpre ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl Hpage Hlow Hhigh).
  - exact (conj Hsource Hroute).
Qed.
