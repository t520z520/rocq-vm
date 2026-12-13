(** * Aligned FP loads: exact-board RAM PMA allows, PMP denies *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailPhysicalBus
  SailRun
  ClockBridge PCBridge
  RamChunks
  SailBridge
  SailScalarPhysicalBus
  PmpEquiv
  Sv39EquivPmpScan
  HartStateEquiv
  ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaFpAlignedLoadPhysicalFault
  ScalarAccessBoardExactPma
  ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaLoadFragmentPmpDenial
  ScalarAccessBoardExactPmaRamRange ScalarAccessBoardExactPmaSplitLoadRangeFaultReflect.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

(** This adapter covers the physical branch of the aligned FP classifier:
    the exact board maps the whole physical fragment as RAM, while the
    privilege-aware PMP scan identifies the first denied byte. The checked
    integer fragment theorem supplies Sail's read-prefix witness; the aligned
    load source theorem then reflects that witness as the FP load fault. *)
Theorem scalar_exact_board_fp_aligned_load_actual_pmp_witness
    h s rom ram fmt va pa ai tlb' translated walk ttrans tfaultpage fault :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let w := scalar_fp_access_width fmt in
  let len := width_bytes w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  is_aligned va w = true ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)] ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = Some fault ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tfaultpage ->
  exists reads prefix_len,
    scalar_read_ranges translate_addr_direct cfg cs priv [] (hart_tlb h) [(va, len)]
      (walk ++ reads)
      (LoadFault ExcLoadAccessFault (scalar_fault_address va pa fault) tlb') /\
    bus_txns_step bus (walk ++ reads) ram ram /\
    flat_map data_read_bytes reads = addressed_bytes pa (mem_read_bytes ram pa prefix_len) /\
    load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w
      (walk ++ reads)
      (LoadFault ExcLoadAccessFault (scalar_fault_address va pa fault) tlb') /\
    exists trace, sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va) (width_bytes_Z w)
      (ST.Load ST.Data) ai false false false)
    (s, mem)
    (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
      scalar_address_exception_context (ST.E_Load_Access_Fault tt)
        (scalar_fault_address va pa fault), sail_pc translated)))
    (translated, mem) trace.
Proof.
  intros cs priv eff w len mem handle Haligned Hranges Htable Htable_translated
    Hhtif Hai Hgva Hpmp Hlegal Hrange Hdenied Htranslation Hbus Htranslate Hpage.
  destruct (scalar_exact_board_ram_range_permissions 0x80000000 translated pa len false
    ltac:(lia) ltac:(unfold len; destruct w; cbv [width_bytes]; lia) Hrange Htable_translated)
    as (Hpma & _).
  destruct (scalar_exact_board_load_fragment_pmp_denied
    0x80000000 cs priv (hart_tlb h) tlb' s translated rom ram va pa fault len [] ai walk
    ttrans tfaultpage ltac:(lia)
    ltac:(unfold len; destruct w; cbv [width_bytes]; lia)
    Htable_translated Hhtif Hai Hgva Hpmp Hlegal Hrange Hdenied Htranslation Hbus
    Htranslate Hpage)
    as [reads' [prefix_len' [tactual [Hranges' [Hbus' [Hbytes' [Hlenprefix Hsail]]]]]]].
  assert (Hroute : scalar_exact_board_load_fragment_route cs priv (hart_tlb h)
      va len (walk ++ reads') ExcLoadAccessFault
      (scalar_fault_address va pa fault) tlb' walk).
  { right. exists pa. split; [reflexivity|]. split; [exact Htranslation|].
    right. exists fault, reads'. repeat split; assumption. }
  assert (Hload : load_scalar_using translate_addr_direct cfg cs priv []
      (hart_tlb h) va w (walk ++ reads')
      (LoadFault ExcLoadAccessFault (scalar_fault_address va pa fault) tlb')).
  { eapply scalar_exact_board_fp_aligned_load_physical_fault_source;
      [exact Haligned|exact Hranges|exact Htable|exact Hroute|exact Hranges'|exact Hbus']. }
  exists reads', prefix_len'.
  split; [exact Hranges'|].
  split; [exact Hbus'|].
  split; [exact Hbytes'|].
  split; [exact Hload|].
  eexists; exact Hsail.
Qed.
