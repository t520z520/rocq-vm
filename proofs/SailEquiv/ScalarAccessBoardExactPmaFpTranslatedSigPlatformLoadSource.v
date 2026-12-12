(** * Source FLW retirement at the translated SIG platform register *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus SeqMacroOutcome
  ScalarAccessSourceFpLoadRetirement ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_sig_platform_flw_source `{FloatOps}
    h sys fetched served irqs mtime rs rd imm raw fetch_txns walk tlb_fetch ic tlb_load :
  let va := bv_add (read_xreg h rs) imm in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let pa := scalar_sig_platform_load_pa in
  let hf := set_icache (set_tlb h tlb_load) ic in
  let retired := retire_to (write_freg hf rd (box_f32 (Z_to_bv 32 0)))
    (bv_add_Z (hart_pc h) 4) in
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  hart_sbuf h = [] ->
  fp_enabled cs = true ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk 4 raw (Some (I_FLoad Fp32 rd rs imm)) tlb_fetch ic) ->
  bus_txns_step bus fetch_txns sys fetched ->
  is_aligned va W4 = true ->
  translate_addr_direct cfg cs tlb_fetch priv AccLoad va walk (TransOk pa tlb_load) ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa W4 AccLoad = true ->
  bus_txns_step bus walk fetched served ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
    (mkHartMacroObservation HRetired (fetch_txns ++ (walk ++ [scalar_sig_platform_load_txn])))
    retired served.
Proof.
  intros va cs priv pa hf retired Hwait Hnone Hempty Hfp Hfetch Hfetch_bus
    Halign Htranslate Hallow Hwalk.
  pose proof (scalar_exact_board_translated_aligned_sig_platform_load_source
    va cs priv tlb_fetch tlb_load walk fetched served Halign Htranslate Hwalk) as Hdata.
  cbv zeta in Hdata. unfold pa in Hallow. rewrite Hallow in Hdata.
  destruct Hdata as (Hload & Hbus & _).
  exact (scalar_source_fp_load_retirement_from_served_data bus cfg irqs mtime h sys fetched served
    Fp32 rs rd imm raw tlb_fetch ic tlb_load (word_to_le_bytes W4 scalar_sig_platform_load_value)
    fetch_txns (walk ++ [scalar_sig_platform_load_txn])
    Hwait Hnone Hempty Hfp Hfetch Hload Hfetch_bus Hbus).
Qed.
