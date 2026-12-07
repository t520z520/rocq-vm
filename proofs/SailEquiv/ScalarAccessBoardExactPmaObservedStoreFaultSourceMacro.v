(** * Form a source labeled trap macro from a reflected STORE fault *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge BoundaryOutcomeAgreement
  SeqMacroOutcome StoreBuffer RamChunks IrqEquivActive ScalarAccessExecuteStore ScalarAccessStoreMacro
  ScalarAccessStoreTrapMacro ScalarAccessWriteRangePageFaultTrace.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_observed_store_fault_source_macro `{FloatOps}
    ram_size h irqs mtime w rs1 rs2 (imm : mword 12) raw tlb1 ic tlb2
    fetch_txns data_txns ram final_ram exc fva reported :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let payload := scalar_store_payload w (read_xreg h rs2) in
  let bytes := bv_to_little_endian (width_bytes_Z w) 8 (bv_unsigned payload) in
  let fetched := set_icache (set_tlb h tlb2) ic in
  let htrap := apply_trap fetched false (exception_code exc) fva in
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk 4 raw (Some (I_Store w rs1 rs2 (sext64 imm))) tlb1 ic) ->
  bus_txns_step bus fetch_txns ram ram ->
  store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) [] tlb1
    va w bytes data_txns (StoreFault exc fva [] tlb2) ->
  bus_txns_step bus data_txns ram final_ram ->
  sail_exception_outcome reported = HTrap false (exception_code exc) fva ->
  hart_sbuf htrap = [] /\
  hart_tlb htrap = tlb2 /\
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation (sail_exception_outcome reported) (fetch_txns ++ data_txns))
    htrap final_ram.
Proof.
  intros board cfg bus va payload bytes fetched htrap Hempty Hwait Hnone Hfetch Hfetch_bus
    Hreflected Hdata_bus Hlabel.
  assert (Hstore : store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h)
    (hart_sbuf h) tlb1 va w (word_to_le_bytes w (read_xreg h rs2))
    data_txns (StoreFault exc fva [] tlb2)).
  { rewrite Hempty, <- (scalar_store_payload_agrees w (read_xreg h rs2)).
    exact Hreflected. }
  assert (Hfetched_empty : hart_sbuf fetched = []) by exact Hempty.
  pose proof (set_sbuf_nil_of_empty fetched Hfetched_empty) as Hfetched.
  destruct (scalar_store_fault_trap_keeps_result h ic [] tlb2 exc fva) as [Htrap_empty Htlb].
  change (hart_sbuf (apply_trap (set_sbuf fetched []) false (exception_code exc) fva) = [])
    in Htrap_empty.
  change (hart_tlb (apply_trap (set_sbuf fetched []) false (exception_code exc) fva) = tlb2)
    in Htlb.
  rewrite Hfetched in Htrap_empty, Htlb. fold htrap in Htrap_empty, Htlb.
  split; [exact Htrap_empty|]. split; [exact Htlb|].
  assert (Hbus : bus_txns_step bus (fetch_txns ++ data_txns) ram final_ram).
  { exact (bus_txns_step_append bus fetch_txns data_txns ram ram final_ram Hfetch_bus Hdata_bus). }
  assert (Hdrain : bus_txns_step bus (map drain_txn (hart_sbuf htrap)) final_ram final_ram).
  { rewrite Htrap_empty. constructor. }
  assert (Hsource := scalar_source_store_fault_macro cfg translate_addr_direct irqs mtime h ram
    final_ram final_ram bus w imm rs1 rs2 raw tlb1 ic tlb2 fetch_txns data_txns exc fva []
    Hempty Hwait Hnone Hfetch Hstore Hbus).
  cbv zeta in Hsource.
  fold fetched in Hsource. rewrite Hfetched in Hsource. fold htrap in Hsource.
  specialize (Hsource Hdrain).
  rewrite (set_sbuf_nil_of_empty htrap Htrap_empty), Htrap_empty, app_nil_r in Hsource.
  now rewrite Hlabel.
Qed.
