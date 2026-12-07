(** * Reflect a generated Bare singleton LOAD PMA fault to the source route *)
From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus PmpEquiv
  HartStateEquiv ClockBridge PCBridge
  Sv39EquivPmpScan
  ScalarAccessBoardExactPmaRamRange ScalarAccessBoardExactPmaBareLoadDenial
  RamChunks ScalarAccessSourceRamTrace ScalarAccessSourceGeometry ScalarAccessMisalignedRam
  ScalarAccessFaultAddress ScalarAccessOrdinaryTrapHandler
  ScalarAccessPaging
  ScalarAccessBoardExactPma.

Import ListNotations.
Open Scope Z_scope.

(** A generated virtual read that actually fails at the singleton Bare PMA
    check has the source access-fault route.  Determinism identifies its exact
    trap value, trace, and unchanged register/device/memory endpoint. *)
Theorem scalar_exact_board_bare_single_fragment_load_pma_error_reflects
    ram_size cs priv tlb s rom ram va w reported final trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let eff := effective_priv cs priv AccLoad in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let width := width_bytes_Z w in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) va in
  0 < ram_size <= 0x80000000 ->
  is_aligned va w = false ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions ram_size ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pma_check_range cfg va width AccLoad false false = None ->
  sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Err reported) final trace ->
  exists reads canonical_trace,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w reads
      (LoadFault ExcLoadAccessFault va tlb) /\
    final = (s, mem) /\
    reported = ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s) /\
    trace = canonical_trace.
Proof.
  intros board cfg mem handle eff ai width ctx Hsize Hmisalign Hprofile Hbare Htable
    Hpmp Hlegal Hpma Hactual.
  destruct (scalar_exact_board_bare_single_fragment_load_pma_denied
    ram_size cs priv tlb s rom ram va w Hsize Hmisalign Hprofile Hbare Htable Hpmp Hlegal Hpma)
    as (canonical_trace & Hsource & Hcanonical).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hcanonical)
    as (Hreported & Hfinal & Htrace).
  injection Hreported as Hreported. subst reported.
  exists [], canonical_trace. repeat split; try assumption; reflexivity.
Qed.

(** The contained RAM PMP-denial route has the same reverse adapter.  The
    successful lower chunks retain their exact served bytes and residual trace. *)
Theorem scalar_exact_board_bare_single_fragment_load_pmp_error_reflects
    ram_size cs priv tlb s rom ram va fault w reported final trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccLoad in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let len := width_bytes w in
  let width := width_bytes_Z w in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) fault in
  0 < ram_size <= 0x80000000 ->
  is_aligned va w = false ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) va len = true ->
  scalar_first_denied (scalar_physical_checks cs (effective_priv cs priv AccLoad)
    AccLoad va len pma_ram_attrs) = Some fault ->
  sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Err reported) final trace ->
  exists reads prefix_len canonical_trace,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w reads
      (LoadFault ExcLoadAccessFault fault tlb) /\
    bus_txns_step bus reads ram ram /\
    Forall scalar_ram_load_store_success reads /\
    flat_map data_read_bytes reads = addressed_bytes va (mem_read_bytes ram va prefix_len) /\
    (prefix_len <= len)%nat /\
    final = (s, mem) /\
    reported = ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s) /\
    trace = canonical_trace.
Proof.
  intros board cfg mem handle bus eff ai len width ctx Hsize Hmisalign Hprofile Hbare Htable
    Hhtif Hpmp Hlegal Hrange Hdenied Hactual.
  destruct (scalar_exact_board_bare_single_fragment_load_pmp_denied
    ram_size cs priv tlb s rom ram va fault w Hsize Hmisalign Hprofile Hbare Htable
    Hhtif Hpmp Hlegal Hrange Hdenied)
    as (reads & prefix_len & canonical_trace & Hsource & Hbus & Hsuccess & Hbytes & Hprefix & Hcanonical).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hcanonical)
    as (Hreported & Hfinal & Htrace).
  injection Hreported as Hreported. subst reported.
  exists reads, prefix_len, canonical_trace.
  repeat split; try assumption; reflexivity.
Qed.
