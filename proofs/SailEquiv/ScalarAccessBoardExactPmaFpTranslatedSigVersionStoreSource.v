(** * Source FSW retirement at the translated SIG version register *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome StoreBuffer RamChunks ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreFromWalk
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardSigStoreRouteFocused
  BoardMmioTrace IrqEquivActive.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_sig_version_fsw_source `{FloatOps}
    h initial after_fetch irqs mtime rs src (imm : mword 12) raw fetch_txns walk
    tlb_fetch tlb_data ic :
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let source := read_freg h src in
  let txn := scalar_board_sig_version_store_txn_focused (scalar_store_payload W4 source) in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_sbuf h = [] ->
  fp_enabled (hart_csr h) = true ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk 4 raw (Some (I_FStore Fp32 rs src (sext64 imm))) tlb_fetch ic) ->
  is_aligned va W4 = true ->
  translate_addr_direct cfg (hart_csr h) tlb_fetch (hart_priv h) AccStore va walk
    (TransOk scalar_board_sig_version_write_pa_focused tlb_data) ->
  pmp_check (csr_pmp (hart_csr h))
    (effective_priv (hart_csr h) (hart_priv h) AccStore)
    scalar_board_sig_version_write_pa_focused W4 AccStore = true ->
  bus_txns_step bus fetch_txns initial after_fetch ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram after_fetch) (sys_ram after_fetch) ->
  Forall (fun t => req_in_range 0x80000000 (vb_ram_size board) (fst t) = true) walk ->
  bus_txns_step bus walk after_fetch after_fetch ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h initial
    (mkHartMacroObservation HRetired (fetch_txns ++ (walk ++ [txn])))
    (set_sbuf
      (retire_to (set_sbuf (set_icache (set_tlb h tlb_data) ic) [])
        (bv_add_Z (hart_pc h) 4)) []) after_fetch /\
  bus_txns_step bus (walk ++ [txn]) after_fetch after_fetch /\
  board_mmio_trace board (walk ++ [txn]) = [txn].
Proof.
  intros va source txn Hwait Hnone Hempty Hfp Hfetch Halign Htranslate Hallow
    Hfetch_bus Hwalk Hwalk_requests Hwalk_bus.
  assert (Hstore : store_scalar_using translate_addr_direct cfg (hart_csr h)
      (hart_priv h) [] tlb_fetch va W4 (word_to_le_bytes W4 source)
      (walk ++ [txn]) (StoreOk [] tlb_data)).
  { unfold txn.
    exact (scalar_exact_board_translated_aligned_sig_store_source va source
      (hart_csr h) (hart_priv h) tlb_fetch tlb_data walk Halign Htranslate Hallow). }
  pose proof (scalar_sail_board_sig_version_store_route_append_focused
    (vb_ram_size board) after_fetch walk (scalar_store_payload W4 source)
    Hwalk_requests Hwalk_bus) as [Hdata_bus Hprojection].
  assert (Hstep : hart_step_direct_labeled cfg irqs mtime h
      (HRetired, HBus (fetch_txns ++ (walk ++ [txn])))
      (retire_to (set_sbuf (set_icache (set_tlb h tlb_data) ic) [])
        (bv_add_Z (hart_pc h) 4))).
  { rewrite <- (set_sbuf_nil_of_empty (set_icache (set_tlb h tlb_data) ic) Hempty).
    eapply StepUsing_FP_Store with (fw := Fp32); try eassumption.
    rewrite Hempty. exact Hstore. }
  assert (Hbus : bus_txns_step bus (fetch_txns ++ (walk ++ [txn])) initial after_fetch).
  { eapply bus_txns_step_append; eassumption. }
  assert (Hretired : hart_sbuf
      (retire_to (set_sbuf (set_icache (set_tlb h tlb_data) ic) [])
        (bv_add_Z (hart_pc h) 4)) = []).
  { reflexivity. }
  pose proof (LabeledMacro translate_addr_direct cfg irqs mtime bus h initial
    HRetired (HBus (fetch_txns ++ (walk ++ [txn])))
    (retire_to (set_sbuf (set_icache (set_tlb h tlb_data) ic) [])
      (bv_add_Z (hart_pc h) 4)) after_fetch after_fetch Hempty
    (LabeledBoundaryBus _ _ _ _ _ _ _ _ Hstep) Hbus) as Hmacro.
  rewrite Hretired in Hmacro. cbn in Hmacro.
  specialize (Hmacro (BusTxns_Nil bus after_fetch)).
  rewrite app_nil_r, (set_sbuf_nil_of_empty _ Hretired) in Hmacro.
  split; [exact Hmacro|]. exact (conj Hdata_bus Hprojection).
Qed.
