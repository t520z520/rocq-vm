(** * An accepted low-page CLINT store survives a high-page translation fault *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstWord MemComposition RamChunks.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStore SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus PCBridge ClockBridge.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_accepted_first_store_high_translation_fault
    cs priv tlb va second walk_low pa tlb_mid walk_high exc
    sys sys_walk after (source : word64) :
  let eff := effective_priv cs priv AccStore in
  let bytes := word_to_le_bytes W8 source in
  let payload := le_bytes_to_word64 (firstn 4 (firstn 4 bytes)) in
  let txn := (BusStore pa W4 payload, BusOk (Z_to_bv 64 0)) in
  let written := BuildSysState (sys_harts sys_walk) (sys_rom sys_walk) (sys_ram sys_walk)
    (clint_write_reg 1 (sys_clint sys_walk) 0xBFFC W4 payload)
    (sys_plic sys_walk) (sys_uart sys_walk) (sys_blk sys_walk) (sys_sig sys_walk) in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa tlb_mid) ->
  bus_txns_step bus walk_low sys sys_walk ->
  scalar_uniform_width pa 4 = W4 ->
  scalar_clint_window pa 4 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high (TransFault exc) ->
  bus_txns_step bus walk_high written after ->
  bv_unsigned pa = 0x0200BFFC /\
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 bytes
    (walk_low ++ txn :: walk_high) (StoreFault exc (fst second) [] tlb_mid) /\
  bus_txns_step bus (walk_low ++ txn :: walk_high) sys after.
Proof.
  intros eff bytes payload txn written Hva Hactive Hplan Hlow Hwalk Hwidth Hwindow
    Haccept Hallow Hhigh Hroute.
  assert (Hsource_high : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb_mid
    [second] (skipn 4 bytes) walk_high (StoreFault exc (fst second) [] tlb_mid)).
  { destruct second as [address len]. simpl in Hhigh |- *.
    now apply ScalarWriteRangesTranslationFault. }
  exact (scalar_exact_board_clint_translated_accepted_first_store cs priv tlb va W8 4
    second walk_low pa tlb_mid sys sys_walk after walk_high
    (StoreFault exc (fst second) [] tlb_mid) source
    Hva Hactive Hplan Hlow Hwalk Hwidth Hwindow Haccept Hallow Hsource_high Hroute).
Qed.

Lemma sail_clint_translated_high_store_translation_fault va ai
    (payload : mword 32) written final mem_before mem_after ctx ttranslate :
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg final, ctx, sail_pc final) in
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data)
    (ST.AccessInfo_eff_privilege ai))
    (written, mem_before) (Values.Err (ctx, tt)) (final, mem_after) ttranslate ->
  exists trace,
    sail_run handle
      (Sail.translate_and_write_value (ST.Virtaddr va) 4 payload
        (ST.Store ST.Data) ai false false false)
      (written, mem_before) (Values.Err outcome) (final, mem_after) trace.
Proof.
  intros outcome Htranslate.
  assert (Htrap : exists trace,
    sail_run handle (Sail.trap ctx) (final, mem_after) outcome (final, mem_after) trace).
  { unfold Sail.trap, outcome, sail_priv_reg, sail_pc.
    eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap as [ttrap Htrap].
  exists (ttranslate ++ ttrap).
  unfold Sail.translate_and_write_value.
  eapply sail_run_bind; [exact Htranslate|].
  cbn beta iota zeta. rewrite <- (app_nil_r ttrap).
  eapply sail_run_bind with (tr1 := ttrap) (tr2 := []); [exact Htrap|constructor].
Qed.
