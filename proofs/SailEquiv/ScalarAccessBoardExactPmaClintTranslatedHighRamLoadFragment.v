(** * A translated RAM high word following a CLINT low word *)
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

Lemma scalar_exact_board_ram_high_word_payload_bytes ram pa :
  word_to_le_bytes W4 (bv_zero_extend 64 (scalar_ram_read_payload ram pa 4)) =
  mem_read_bytes ram pa 4.
Proof.
  assert (Hlength : length (mem_read_bytes ram pa 4) = width_bytes W4).
  { apply length_mem_read_bytes. }
  assert (Hbound : 0 <= little_endian_to_bv 8 (mem_read_bytes ram pa 4) < bv_modulus 32).
  { pose proof (little_endian_to_bv_bound 8 (mem_read_bytes ram pa 4)) as Hbound.
    rewrite length_mem_read_bytes in Hbound. exact Hbound. }
  transitivity (word_to_le_bytes W4 (le_bytes_to_word64 (mem_read_bytes ram pa 4))).
  - unfold word_to_le_bytes. f_equal.
    unfold le_bytes_to_word64, scalar_ram_read_payload.
    change (bv_unsigned (bv_zero_extend 64 (Z_to_bv 32
      (little_endian_to_bv 8 (mem_read_bytes ram pa 4)))) =
      bv_unsigned (Z_to_bv 64 (little_endian_to_bv 8 (mem_read_bytes ram pa 4)))).
    rewrite bv_zero_extend_unsigned by lia.
    rewrite (Z_to_bv_small 32 _ Hbound).
    symmetry. apply Z_to_bv_small.
    change (0 <= little_endian_to_bv 8 (mem_read_bytes ram pa 4) < 18446744073709551616).
    change (0 <= little_endian_to_bv 8 (mem_read_bytes ram pa 4) < 4294967296) in Hbound.
    lia.
  - exact (bytes_word_roundtrip W4 _ Hlength).
Qed.

Theorem scalar_exact_board_translated_high_ram_load_fragment
    cs priv tlb tlb' mid high sys va pa ai walk translate_trace :
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (mid, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (high, mem) translate_trace ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) high =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) high = None ->
  R_pmp cs high ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa 4 pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 4 = true ->
  scalar_source_single_hart sys ->
  bus_txns_step ram_bus walk ram ram ->
  exists reads trace,
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, 4%nat)] (walk ++ reads)
      (LoadOk (mem_read_bytes ram pa 4) tlb') /\
    bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ reads)
      sys (scalar_source_board_ram sys ram) /\
    board_mmio_trace board (walk ++ reads) = [] /\
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) 4 (ST.Load ST.Data) ai false false false)
      (mid, mem) (Values.Ok (ST.Physaddr pa, scalar_ram_read_payload ram pa 4)) (high, mem) trace.
Proof.
  intros eff ram mem Hpriv Hsource Htranslate Htable Hhtif Hpmp Hlegal Hallow Hrange Hsingle Hwalk.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000).
  { split; [reflexivity | apply Z.le_refl]. }
  assert (Hlen : (1 <= 4 <= 8)%nat) by (clear; lia).
  destruct (scalar_exact_board_ram_range_permissions 0x80000000 high pa 4 false
    Hsize Hlen Hrange Htable) as (Hpma & Hsail_pma & Hnowrap & Hclint & Hsig).
  destruct (scalar_translated_ram_range_agrees board cfg translate_addr_direct cs priv tlb tlb'
    mid high (sys_rom sys) ram va pa 4 ai pma_ram_attrs walk translate_trace Hlen Hpriv
    Hsource Htranslate Hsail_pma Hpma eq_refl Hpmp Hlegal Hallow Hrange Hnowrap Hhtif Hclint Hsig)
    as (reads & trail & Hreads & Hram_reads & Hrun).
  assert (Hram_trace : bus_txns_step ram_bus (walk ++ reads) ram ram).
  { eapply bus_txns_step_append; [exact Hwalk | exact Hram_reads]. }
  pose proof (scalar_direct_read_ranges_success_trace _ _ _ _ _ _ _ _ _ Hreads) as Hsuccess.
  pose proof (scalar_successful_ram_transactions_routable board (walk ++ reads) ram ram
    Hsuccess Hram_trace) as Hrequests.
  exists reads, (translate_trace ++ trail). split; [exact Hreads|]. split.
  - exact (scalar_sail_board_ram_trace_routes 0x80000000 (walk ++ reads) sys ram
      Hsingle Hrequests Hram_trace).
  - split; [|exact Hrun].
    apply sail_board_ram_traffic_projects_empty.
    eapply Forall_impl; [|exact Hrequests].
    intros txn Hrequest. exact (proj1 Hrequest).
Qed.
