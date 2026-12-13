(** * Compose a successful translated CLINT word with a high access fault *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv MemComposition
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge ScalarAccessTrapHandler
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoad
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  ScalarAccessBoardExactPmaClintTranslatedWordLoadFaultSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_accepted_first_load_high_access_fault
    va pa_low second cs priv tlb tlb_mid tlb' walk_low high_trace target
    sys sys_mid sys_high s mid high ai (payload : mword 32) tpage tlow thigh :
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let mem_mid := mkSailPhysicalMemory (sys_rom sys_mid) (sys_ram sys_mid) in
  let mem_high := mkSailPhysicalMemory (sys_rom sys_high) (sys_ram sys_high) in
  let fault_va := fst second in
  let served := (BusLoad pa_low W4 RData, BusOk (bv_zero_extend 64 payload)) in
  let data_trace := walk_low ++ served :: high_trace in
  let trap := ST.Trap (ST.register_lookup sail_priv_reg high,
    scalar_fault_context true false target (Sail.zeros' 5), sail_pc high) in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  bus_txns_step bus walk_low sys sys_mid ->
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true ->
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid [second] high_trace
    (LoadFault ExcLoadAccessFault target tlb') ->
  bus_txns_step bus high_trace sys_mid sys_high ->
  sail_clint_transaction 0x02000000 0xC0000 (BusLoad pa_low W4 RData) (sys_clint sys_mid) =
    (BusOk (bv_zero_extend 64 payload), sys_clint sys_mid) ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) tpage ->
  sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) 4 (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (ST.Physaddr pa_low, payload)) (mid, mem_mid) tlow ->
  sail_run handle (Sail.translate_and_read_value (ST.Virtaddr fault_va) 4 (ST.Load ST.Data) ai false false false)
    (mid, mem_mid) (Values.Err trap) (high, mem_high) thigh ->
  exists trace,
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) 8 (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err trap) (high, mem_high) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 data_trace
      (LoadFault ExcLoadAccessFault target tlb') /\
    bus_txns_step bus data_trace sys sys_high.
Proof.
  intros eff mem mem_mid mem_high fault_va served data_trace trap
    Hmis Hactive Hplan Hsrc_low Hwalk_low Hwidth_low Hwindow_low Haccept Hallow_low
    Hsource_second Hroute_high Hresponse Hpage Hlow Hhigh.
  destruct (scalar_exact_board_clint_translated_accepted_first_load_response
    cs priv tlb va W8 4%nat second walk_low pa_low tlb_mid sys sys_mid sys_high
    high_trace (LoadFault ExcLoadAccessFault target tlb')
    Hmis Hactive Hplan Hsrc_low Hwalk_low Hwidth_low Hwindow_low Haccept Hallow_low
    Hsource_second Hroute_high) as (v & _ & Hresult & Hsource & Hroute).
  rewrite Hresponse in Hresult. injection Hresult as Hvalue. subst v.
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists trace, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) trace).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hpre as [tpre Hpre].
  exists (tpre ++ tpage ++ tlow ++ thigh).
  split.
  - exact (sail_clint_translated_first_word_read_high_fault handle
      ltac:(intros T e [regs ram]; reflexivity) va second ai (ST.Physaddr pa_low) payload
      (s, mem) (mid, mem_mid) (high, mem_high) current trap tpre tpage tlow thigh
      Hplan Hpre ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl Hpage Hlow Hhigh).
  - exact (conj Hsource Hroute).
Qed.
