(** * Paged W8 CLINT read followed by a second-page translation fault *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ClockBridge PCBridge ScalarAccessTrapHandler MemComposition
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoad
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_accepted_first_load_high_translation_fault
    va pa second cs priv tlb tlb_mid walk_low walk_high sys sys_mid sys_high exc :
  let eff := effective_priv cs priv AccLoad in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa tlb_mid) ->
  bus_txns_step bus walk_low sys sys_mid ->
  scalar_uniform_width pa 4%nat = W4 ->
  scalar_clint_window pa 4 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad (fst second) walk_high (TransFault exc) ->
  bus_txns_step bus walk_high sys_mid sys_high ->
  exists v,
    let req := BusLoad pa W4 RData in
    sail_clint_transaction 0x02000000 0xC0000 req (sys_clint sys_mid) =
      (BusOk v, sys_clint sys_mid) /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
      (walk_low ++ (req, BusOk v) :: walk_high) (LoadFault exc (fst second) tlb_mid) /\
    bus_txns_step bus (walk_low ++ (req, BusOk v) :: walk_high) sys sys_high.
Proof.
  intros eff Hmis Hactive Hplan Hlow Hwalk Hwidth Hwindow Haccept Hallow Hhigh Hroute.
  assert (Hsource_high : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid
    [second] walk_high (LoadFault exc (fst second) tlb_mid)).
  { destruct second as [address len]. simpl in Hhigh |- *.
    now apply ScalarReadRangesTranslationFault. }
  destruct (scalar_exact_board_clint_translated_accepted_first_load_response
    cs priv tlb va W8 4%nat second walk_low pa tlb_mid sys sys_mid sys_high
    walk_high (LoadFault exc (fst second) tlb_mid)
    Hmis Hactive Hplan Hlow Hwalk Hwidth Hwindow Haccept Hallow Hsource_high Hroute)
    as (v & _ & Hresponse & Hload & Hbus).
  exists v. exact (conj Hresponse (conj Hload Hbus)).
Qed.

Lemma sail_clint_translated_high_load_translation_fault va ai
    mid final mem_before mem_after ctx ttranslate :
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg final, ctx, sail_pc final) in
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
    (ST.AccessInfo_eff_privilege ai))
    (mid, mem_before) (Values.Err (ctx, tt)) (final, mem_after) ttranslate ->
  exists trace,
    sail_run handle
      (Sail.translate_and_read_value (ST.Virtaddr va) 4 (ST.Load ST.Data) ai false false false)
      (mid, mem_before) (Values.Err outcome) (final, mem_after) trace.
Proof.
  intros outcome Htranslate.
  assert (Htrap : exists trace,
    sail_run handle (Sail.trap ctx) (final, mem_after) outcome (final, mem_after) trace).
  { unfold Sail.trap, outcome, sail_priv_reg, sail_pc.
    eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap as [ttrap Htrap].
  exists (ttranslate ++ ttrap).
  unfold Sail.translate_and_read_value.
  eapply sail_run_bind; [exact Htranslate|].
  cbn beta iota zeta. rewrite <- (app_nil_r ttrap).
  eapply sail_run_bind with (tr1 := ttrap) (tr2 := []); [exact Htrap|constructor].
Qed.

Theorem scalar_exact_board_clint_translated_first_load_high_translation_fault_pair
    va pa second cs priv tlb tlb_mid walk_low walk_high sys sys_mid sys_high exc
    s mid ai (payload : mword 32) ctx tpage tlow ttranslate :
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let mem_mid := mkSailPhysicalMemory (sys_rom sys_mid) (sys_ram sys_mid) in
  let mem_high := mkSailPhysicalMemory (sys_rom sys_high) (sys_ram sys_high) in
  let fault_va := fst second in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg mid, ctx, sail_pc mid) in
  let request := BusLoad pa W4 RData in
  let served := (request, BusOk (bv_zero_extend 64 payload)) in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa tlb_mid) ->
  bus_txns_step bus walk_low sys sys_mid ->
  scalar_uniform_width pa 4%nat = W4 ->
  scalar_clint_window pa 4 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad fault_va walk_high (TransFault exc) ->
  bus_txns_step bus walk_high sys_mid sys_high ->
  sail_clint_transaction 0x02000000 0xC0000 request (sys_clint sys_mid) =
    (BusOk (bv_zero_extend 64 payload), sys_clint sys_mid) ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) tpage ->
  sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) 4 (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (ST.Physaddr pa, payload)) (mid, mem_mid) tlow ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr fault_va) (ST.Load ST.Data)
    (ST.AccessInfo_eff_privilege ai))
    (mid, mem_mid) (Values.Err (ctx, tt)) (mid, mem_high) ttranslate ->
  exists trace,
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) 8 (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (mid, mem_high) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
      (walk_low ++ served :: walk_high) (LoadFault exc fault_va tlb_mid) /\
    bus_txns_step bus (walk_low ++ served :: walk_high) sys sys_high.
Proof.
  intros eff mem mem_mid mem_high fault_va outcome request served Hmis Hactive Hplan
    Hsrc_low Hwalk_low Hwidth Hwindow Haccept Hallow Hsrc_high Hwalk_high Hresponse
    Hpage Hlow Htranslation.
  destruct (scalar_exact_board_clint_translated_accepted_first_load_high_translation_fault
    va pa second cs priv tlb tlb_mid walk_low walk_high sys sys_mid sys_high exc
    Hmis Hactive Hplan Hsrc_low Hwalk_low Hwidth Hwindow Haccept Hallow Hsrc_high Hwalk_high)
    as (v & Hresult & Hsource & Hroute).
  change (sail_clint_transaction 0x02000000 0xC0000 request (sys_clint sys_mid) =
    (BusOk v, sys_clint sys_mid)) in Hresult.
  rewrite Hresponse in Hresult. injection Hresult as Hvalue. subst v.
  destruct (sail_clint_translated_high_load_translation_fault fault_va ai
    mid mid mem_mid mem_high ctx ttranslate Htranslation) as (thigh & Hhigh).
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists trace, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) trace).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hpre as [tpre Hpre].
  exists (tpre ++ tpage ++ tlow ++ thigh).
  split.
  - exact (sail_clint_translated_first_word_read_high_fault handle
      ltac:(intros T e [regs ram]; reflexivity) va second ai (ST.Physaddr pa) payload
      (s, mem) (mid, mem_mid) (mid, mem_high) current outcome tpre tpage tlow thigh
      Hplan Hpre ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl Hpage Hlow Hhigh).
  - exact (conj Hsource Hroute).
Qed.
