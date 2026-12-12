(** * Bare timer branch of a misaligned CLINT store fault *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ClockBridge PCBridge FenceEquiv HartStateEquiv PmpEquiv ScalarAccessDirectTranslationCache
  ScalarAccessBoardCachePostlude ScalarAccessPaging ScalarPagingProfilePreservation
  SatpModePreservation Sv39EquivPmpScan ClintEquiv_Profile ClintEquiv_TimerW4Store SailIrqUpdate ScalarAccessBoardExactPma
  ScalarAccessFaultAddress ScalarAccessOrdinaryTrapHandler ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaClintW8PlusFourLoadSource
  ScalarAccessBoardExactPmaClintW8PlusFourStoreSource
  ScalarAccessBoardExactPmaClintW8PlusFourVirtualStore ScalarAccessBoardClintHartFrame.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_bare_misaligned_clint_timer_store_fault_body
    timer (source : word64) h sys entry :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let pa := scalar_clint_w8_plus_four_load_addr (Some timer) in
  let fault := scalar_clint_w8_plus_four_fault_addr (Some timer) in
  let txns := scalar_clint_w8_plus_four_store_txns (Some timer) source in
  let written := scalar_clint_w8_plus_four_store_sys (Some timer) sys source in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  translation_active cs eff = false ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  R_hart h entry ->
  R_scalar_direct_translation_cache tlb entry ->
  R_clint_hart_zero (sys_clint sys) entry ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) entry =
    scalar_exact_board_pma_regions 0x80000000 ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = true ->
  exists body trace,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8
      (word_to_le_bytes W8 source) txns
      (StoreFault ExcStoreAccessFault fault [] tlb) /\
    bus_txns_step bus txns sys written /\
    R_hart h body /\
    R_scalar_direct_translation_cache tlb body /\
    R_clint_hart_zero (sys_clint written) body /\
    (forall q, q <> r_mtime -> q <> r_mtimecmp ->
      ST.register_lookup q body = ST.register_lookup q entry) /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr pa) (width_bytes_Z W8)
        (scalar_store_payload W8 source) (ST.Store ST.Data) ai false false false)
      (entry, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault, sail_pc body)))
      (body, mem) trace.
Proof.
  intros cs priv tlb eff pa fault txns written mem ai Hpaging Hsatp Hbare Hlegal
    Hhart Hcache Hclint Hid Hregions Hfirst Hsecond.
  pose proof (scalar_paging_registers_from_hart h entry eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (scalar_exact_board_clint_w8_plus_four_virtual_store_fault
    (Some timer) source cs priv tlb sys entry Hid Hprofile Hbare Hregions
    Hclint (R_hart_pmp _ _ Hhart) Hlegal Hfirst Hsecond)
    as (trace & Hrun & Hsource & Hroute & Hclint').
  set (body := scalar_clint_w8_plus_four_store_registers (Some timer) sys entry source).
  assert (Hframe : forall q, q <> r_mtime -> q <> r_mtimecmp ->
    ST.register_lookup q body = ST.register_lookup q entry).
  { intros q Htime Hcmp. unfold body.
    apply scalar_clint_w8_plus_four_store_register_frame; assumption. }
  assert (Hrelated : R_hart h body).
  { eapply R_hart_frame_clint; [exact Hhart|].
    intros q Htime Hcmp _. now apply Hframe. }
  assert (Hcache' : R_scalar_direct_translation_cache tlb body).
  { apply scalar_direct_cache_lookup_frame with (s := entry); [|exact Hcache].
    unfold sail_tlb_reg. now rewrite Hframe by discriminate. }
  assert (Htrap_regs : ST.register_lookup sail_priv_reg body =
    ST.register_lookup sail_priv_reg entry /\ sail_pc body = sail_pc entry).
  { split.
    - unfold sail_priv_reg. now rewrite Hframe by discriminate.
    - unfold sail_pc. now rewrite Hframe by discriminate. }
  destruct Htrap_regs as [Hpriv Hpc].
  exists body, trace.
  split.
  - exact Hsource.
  - split; [exact Hroute|].
    split; [exact Hrelated|].
    split; [exact Hcache'|].
    split; [exact Hclint'|].
    split; [exact Hframe|].
    rewrite Hpriv, Hpc. exact Hrun.
Qed.
