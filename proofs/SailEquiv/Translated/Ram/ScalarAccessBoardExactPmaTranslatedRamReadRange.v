(** * A translated exact-board RAM read range *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv SailBridge SailRun PmpEquiv Sv39EquivPmpScan
  SailPhysicalBus SailScalarPhysicalBus RamChunks ScalarAccessReadRam ScalarAccessTranslatedRamRead
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamRange
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessReadRangeSuccessTrace
  BoardMmioTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_translated_ram_read_range
    cs priv tlb tlb' mid high sys va pa len ai walk translate_trace :
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  (1 <= len <= 8)%nat ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (mid, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (high, mem) translate_trace ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) high =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) high = None ->
  R_pmp cs high ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
  scalar_source_single_hart sys ->
  bus_txns_step ram_bus walk ram ram ->
  exists reads trace,
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)] (walk ++ reads)
      (LoadOk (mem_read_bytes ram pa len) tlb') /\
    bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ reads)
      sys sys /\
    board_mmio_trace board (walk ++ reads) = [] /\
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) (Z.of_nat len) (ST.Load ST.Data) ai false false false)
      (mid, mem) (Values.Ok (ST.Physaddr pa, scalar_ram_read_payload ram pa len)) (high, mem) trace.
Proof.
  intros eff ram mem Hlen Hpriv Hsource Htranslate Htable Hhtif Hpmp Hlegal Hallow Hrange Hsingle Hwalk.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000).
  { split; [reflexivity | apply Z.le_refl]. }
  destruct (scalar_exact_board_ram_range_permissions 0x80000000 high pa len false
    Hsize Hlen Hrange Htable) as (Hpma & Hsail_pma & Hnowrap & Hclint & Hsig).
  destruct (scalar_translated_ram_range_agrees board cfg translate_addr_direct cs priv tlb tlb'
    mid high (sys_rom sys) ram va pa len ai pma_ram_attrs walk translate_trace Hlen Hpriv
    Hsource Htranslate Hsail_pma Hpma eq_refl Hpmp Hlegal Hallow Hrange Hnowrap Hhtif Hclint Hsig)
    as (reads & trail & Hreads & Hram_reads & Hrun).
  assert (Hram_trace : bus_txns_step ram_bus (walk ++ reads) ram ram).
  { eapply bus_txns_step_append; [exact Hwalk | exact Hram_reads]. }
  pose proof (scalar_direct_read_ranges_success_trace _ _ _ _ _ _ _ _ _ Hreads) as Hsuccess.
  pose proof (scalar_successful_ram_transactions_routable board (walk ++ reads) ram ram
    Hsuccess Hram_trace) as Hrequests.
  exists reads, (translate_trace ++ trail). split; [exact Hreads|]. split.
  - assert (Hsys : scalar_source_board_ram sys ram = sys).
    { unfold ram. destruct sys. reflexivity. }
    exact (eq_ind (scalar_source_board_ram sys ram)
      (fun final => bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ reads) sys final)
      (scalar_sail_board_ram_trace_routes 0x80000000 (walk ++ reads) sys ram
        Hsingle Hrequests Hram_trace) sys Hsys).
  - split; [|exact Hrun].
    apply sail_board_ram_traffic_projects_empty.
    eapply Forall_impl; [|exact Hrequests].
    intros txn Hrequest. exact (proj1 Hrequest).
Qed.
