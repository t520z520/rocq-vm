(** * Canonical generated context for a source LOAD translation fault *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv
  Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessPaging ScalarAccessTrapHandler ScalarAccessSv39PageFault
  ScalarAccessOrdinaryTrapHandler ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require ScalarAccessBoardExactPmaDataTranslationTrap.

Open Scope Z_scope.

(** This applies at either fragment address. The input hart and generated
    state carry the already-updated TLB when checking the second fragment. *)
Theorem scalar_exact_board_store_translation_fault_context h s rom ram va walk exc :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransFault exc) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  exists exception trace,
    scalar_address_exception exc exception /\
    sail_run (sail_scalar_physical_effects board)
      (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Err (scalar_address_exception_context exception va, tt)) (s, mem) trace /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) trace = walk.
Proof.
  intros board cfg cs priv eff mem Hrel Hcache Hcontrols Hpaging Hsatp Hlegal Hsource Hbus.
  destruct (ScalarAccessBoardExactPmaDataTranslationTrap.scalar_exact_board_data_translation_fault
    h s rom ram AccStore va walk exc Hrel Hcache Hcontrols Hpaging Hsatp Hlegal
    Sv39PermStore Hsource Hbus)
    as (trace & ctx & fault & Hrun & Htrace & Hbits & Hva & _ & Hfault & tag & Hctx).
  assert (Hwalk_bits : Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap ctx) =
    Z_to_bv 6 (exception_code (sv39_walk_exception AccStore fault))).
  { rewrite Hfault. exact Hbits. }
  destruct (scalar_sv39_fault_context_outcome false fault ctx va Hwalk_bits Hva) as [Htag _].
  rewrite Hctx in Htag.
  change (tag = scalar_fault_type false (scalar_sv39_is_page_fault fault)) in Htag.
  set (exception := scalar_fault_type false (scalar_sv39_is_page_fault fault)).
  assert (Hkind : scalar_address_exception exc exception).
  { rewrite <- Hfault. unfold exception. destruct fault; constructor. }
  exists exception, trace. split; [exact Hkind|]. split; [|exact Htrace].
  rewrite Hctx, Htag in Hrun. exact Hrun.
Qed.
