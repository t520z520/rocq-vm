(** * Paged W8 CLINT read followed by a failed second CLINT word *)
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

Theorem scalar_exact_board_clint_translated_accepted_first_load_high_fault
    va pa_low pa_high second cs priv tlb tlb_mid tlb' walk_low walk_high
    sys sys_mid sys_high s mid high ai (payload : mword 32) tpage tlow thigh :
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let mem_mid := mkSailPhysicalMemory (sys_rom sys_mid) (sys_ram sys_mid) in
  let mem_high := mkSailPhysicalMemory (sys_rom sys_high) (sys_ram sys_high) in
  let fault_va := fst second in
  let allowed_high := pmp_check (csr_pmp cs) eff pa_high W4 AccLoad in
  let suffix := if allowed_high then [scalar_clint_window_load_fault_txn pa_high W4] else [] in
  let served := (BusLoad pa_low W4 RData, BusOk (bv_zero_extend 64 payload)) in
  let data_trace := walk_low ++ served :: walk_high ++ suffix in
  let trap := ST.Trap (ST.register_lookup sail_priv_reg high,
    scalar_fault_context true false fault_va (Sail.zeros' 5), sail_pc high) in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  bus_txns_step bus walk_low sys sys_mid ->
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad fault_va walk_high (TransOk pa_high tlb') ->
  bus_txns_step bus walk_high sys_mid sys_high ->
  scalar_clint_window pa_high 4 ->
  (allowed_high = true -> scalar_clint_native_register_rejected pa_high W4) ->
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
      (LoadFault ExcLoadAccessFault fault_va tlb') /\
    bus_txns_step bus data_trace sys sys_high /\
    bus_txns_step bus suffix sys_high sys_high.
Proof.
  intros eff mem mem_mid mem_high fault_va allowed_high suffix served data_trace trap
    Hmis Hactive Hplan Hsrc_low Hwalk_low Hwidth_low Hwindow_low Haccept Hallow_low
    Hsrc_high Hwalk_high Hwindow_high Hreject Hresponse Hpage Hlow Hhigh.
  pose proof (scalar_paged_second_range_translated_word_width cfg cs tlb_mid priv va 4%nat
    second walk_high pa_high tlb' Hplan Hsrc_high) as Hwidth_high.
  destruct (scalar_clint_translated_word_load_fault fault_va pa_high cs priv tlb_mid tlb'
    walk_high sys_mid sys_high Hsrc_high Hwindow_high Hwidth_high Hreject Hwalk_high)
    as (Hsource_high & Htail & Hroute_high).
  assert (Hsecond : second = (fault_va, 4%nat)).
  { unfold fault_va. destruct (scalar_paged_w8_first_four_split va second Hplan) as [_ ->].
    reflexivity. }
  assert (Hsource_second : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid
    [second] (walk_high ++ suffix) (LoadFault ExcLoadAccessFault fault_va tlb')).
  { exact (eq_ind_r (fun range => scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid
      [range] (walk_high ++ suffix) (LoadFault ExcLoadAccessFault fault_va tlb'))
      Hsource_high Hsecond). }
  destruct (scalar_exact_board_clint_translated_accepted_first_load_response
    cs priv tlb va W8 4%nat second walk_low pa_low tlb_mid sys sys_mid sys_high
    (walk_high ++ suffix) (LoadFault ExcLoadAccessFault fault_va tlb')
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
  - exact (conj Hsource (conj Hroute Htail)).
Qed.
