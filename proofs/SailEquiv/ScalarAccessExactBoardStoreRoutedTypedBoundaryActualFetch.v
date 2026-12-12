(** Match a routed STORE and a generated Sail STORE while retaining the
    actual served fetch and data transactions of the source execution. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions gmap.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamStore.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailMacroOutcome.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailBoardInputs.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import MemComposition.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardBoundaryComposition.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaReachableDataProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaActualBaseFetchMatchLean.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredNoInterrupt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaSplitStoreExecuteReflect.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardStoreRoutedApertureRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaActualBaseFetchMatchFromSource.
From RocqVMProofs.SailEquiv Require Import RamWriteAdapter.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarPagingProfilePreservation.
From RocqVMProofs.SailEquiv Require Import SatpModePreservation.
From RocqVMProofs.SailEquiv Require Import Sv39EquivPmpScan.
From RocqVMProofs.SailEquiv Require Import ScalarMstatusModePreservation.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchTotal.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import ScalarAccessDirectTranslationCache.

Open Scope Z_scope.
Import ListNotations.

Section RoutedStoreTypedBoundary.
Context `{FloatOps}.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory (sys : SysState) := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_routed_store_typed_observation
    (irqs : IrqLines) (mtime : word64) (sys sys' : SysState)
    (h : HartState) (s : ST.regstate) (step_no : Z)
    (event_txns canonical_fetch_txns canonical_data_txns : list BusTxn)
    (w : AccessWidth) (rs1 rs2 : reg_id) (imm : bv 12)
    (canonical_tlb : TlbState) (canonical_ic : ICacheState)
    (canonical_sbuf : list StoreBufEntry) (canonical_data_tlb : TlbState)
    (canonical_ram : RamState) (source_boundary : HartState)
    (waiting : bool) (final : ST.regstate) (final_mem : SailPhysicalMemory)
    (trace : list SailEvent)
    (fetched : ST.regstate) (t_fetch : list SailEvent) :
  let raw := encode_store w imm rs1 rs2 in
  let source_imm := sext64 imm in
  (* Routed source-side canonical STORE facts. *)
  hart_priv h = PrivM ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) PrivM AccFetch) = false ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  fetch_instr_direct cfg h canonical_fetch_txns
    (FetchOk 4 raw (Some (I_Store w rs1 rs2 source_imm)) canonical_tlb canonical_ic) ->
  bus_txns_step ram_bus canonical_fetch_txns (sys_ram sys) (sys_ram sys) ->
  store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h)
    (hart_sbuf h) canonical_tlb (bv_add (read_xreg h rs1) source_imm) w
    (word_to_le_bytes w (read_xreg h rs2)) canonical_data_txns
    (StoreOk canonical_sbuf canonical_data_tlb) ->
  bus_txns_step ram_bus canonical_data_txns (sys_ram sys) canonical_ram ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HRetired, HBus event_txns) source_boundary ->
  bus_txns_step route event_txns sys sys' ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) event_txns ->
  (* Typed Sail-side conditions. *)
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  is_aligned (hart_pc h) W2 = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  sail_run handle (Sail.fetch tt)
    (sample_retirement_state (sail_mip_before_callback s), memory sys)
    (ST.F_Base raw) (fetched, memory sys) t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus (hart_csr h)) ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccStore) ->
  (if is_aligned (bv_add (read_xreg h rs1) (sext64 imm)) w then
     forall pa walk tlb2,
       translate_addr_direct cfg (hart_csr h) canonical_tlb (hart_priv h) AccStore
         (bv_add (read_xreg h rs1) (sext64 imm)) walk (TransOk pa tlb2) ->
       bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) ->
       0x80000000 <= bv_unsigned pa
   else if translation_active (hart_csr h)
       (effective_priv (hart_csr h) (hart_priv h) AccStore) &&
       (4096 - bv_unsigned (bv_add (read_xreg h rs1) (sext64 imm)) mod 4096
         <? width_bytes_Z w)%bool then
     scalar_exact_board_split_store_ram_base (set_tlb h canonical_tlb)
       (sys_ram sys) (bv_add (read_xreg h rs1) (sext64 imm))
       (4096 - bv_unsigned (bv_add (read_xreg h rs1) (sext64 imm)) mod 4096)
       (word_to_le_bytes w (read_xreg h rs2))
   else
     forall pa walk tlb2,
       translate_addr_direct cfg (hart_csr h) canonical_tlb (hart_priv h) AccStore
         (bv_add (read_xreg h rs1) (sext64 imm)) walk (TransOk pa tlb2) ->
       bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) ->
       0x80000000 <= bv_unsigned pa) ->
  sail_macro_step handle step_no false (fun _ => true)
    s (memory sys) waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s (memory sys) waiting trace HRetired ->
  exists fetch_txns data_txns actual_ic,
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 4 raw (Some (I_Store w rs1 rs2 source_imm)) canonical_tlb actual_ic) /\
    store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h)
      (hart_sbuf h) canonical_tlb (bv_add (read_xreg h rs1) source_imm) w
      (word_to_le_bytes w (read_xreg h rs2)) data_txns
      (StoreOk canonical_sbuf canonical_data_tlb) /\
    event_txns = fetch_txns ++ data_txns /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    data_txns = canonical_data_txns /\
    bus_txns_step ram_bus data_txns (sys_ram sys) canonical_ram /\
    source_boundary = retire_to
      (set_sbuf (set_icache (set_tlb h canonical_data_tlb) actual_ic) canonical_sbuf)
      (bv_add_Z (hart_pc h) 4) /\
    sys_ram sys' = canonical_ram /\
    exists reflected_data_txns retired final_ram,
      let sys_final := scalar_source_board_tick (scalar_source_board retired sys final_ram) in
      hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) ram_bus h (sys_ram sys)
        (mkHartMacroObservation HRetired (fetch_txns ++ reflected_data_txns)) retired final_ram /\
      R_hart retired final /\
      R_scalar_direct_translation_cache (hart_tlb retired) final /\
      hart_icache retired = actual_ic /\
      waiting = false /\
      final_mem = mkSailPhysicalMemory (sys_rom sys) final_ram /\
      sail_macro_observes_hart_outcome handle step_no false s (memory sys) waiting trace HRetired /\
      scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
      R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
      scalar_board_controls_preserved s final.
Proof.
  intros raw source_imm Hpriv Hbare Hcoherent Hfetch_canonical Hfetch_bus Hstore_canonical
    Hstore_bus Hstep Hroute Hrequests Hboundary Hpc_aligned Hwait Hnone Hactual_fetch
    Hpaging Hsatp Hstatus Hlegal Hpmm Hroute_store Hrun Hobserved.
  destruct (scalar_exact_board_store_routed_aperture_canonical_outcome
      irqs mtime sys sys' h event_txns canonical_fetch_txns canonical_data_txns
      (encode_store w imm rs1 rs2) w rs1 rs2 source_imm canonical_tlb canonical_ic
      canonical_sbuf canonical_data_tlb canonical_ram source_boundary
      Hpriv Hbare Hcoherent Hfetch_canonical Hfetch_bus Hstore_canonical Hstore_bus
      Hstep Hroute Hrequests)
    as (fetch_txns & data_txns & actual_ic & Hfetch & Hstore & Hevent
       & Hfetch_bus_actual & Hdata_eq & Hdata_bus & Hsource_boundary & Hram).
  assert (Hmatched_decode : scalar_exact_board_fetch_match h
      (sample_retirement_state (sail_mip_before_callback s))
      (sys_rom sys) (sys_ram sys) fetch_txns
      (FetchOk 4 (encode_store w imm rs1 rs2)
        (decode32 (encode_store w imm rs1 rs2)) canonical_tlb actual_ic)
      (ST.F_Base (encode_store w imm rs1 rs2)) canonical_tlb fetched t_fetch).
  { eapply scalar_exact_board_actual_base_fetch_match_from_source
      with (source_decoded := Some (I_Store w rs1 rs2 (sext64 imm))).
    - exact Hboundary.
    - exact Hpaging.
    - exact Hsatp.
    - exact Hlegal.
    - exact Hcoherent.
    - exact Hpc_aligned.
    - exact Hactual_fetch.
    - exact Hfetch.
    - exact Hfetch_bus_actual. }
  pose proof (scalar_exact_board_ram_store_reflects
      sys h s step_no w imm rs1 rs2 canonical_tlb actual_ic fetch_txns
      fetched t_fetch waiting final final_mem trace
      Hboundary Hwait Hnone Hmatched_decode Hpaging Hsatp Hstatus Hlegal Hpmm
      Hroute_store Hrun) as Htyped.
  exists fetch_txns, data_txns, actual_ic.
  split; [exact Hfetch|].
  split; [exact Hstore|].
  split; [exact Hevent|].
  split; [exact Hfetch_bus_actual|].
  split; [exact Hdata_eq|].
  split; [exact Hdata_bus|].
  split; [exact Hsource_boundary|].
  split; [exact Hram|].
  exact (proj2 Htyped Hobserved).
Qed.

End RoutedStoreTypedBoundary.
