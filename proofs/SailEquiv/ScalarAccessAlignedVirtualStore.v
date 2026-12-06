(** * Aligned scalar RAM stores through source and generated virtual paths *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessVirtualRamStore ScalarAccessAlignedRange
  ScalarAccessAlignedVirtualLoad ScalarAccessStoreMacro ScalarAccessExecuteStore
  ScalarAccessSourceGeometry ScalarAccessSailPma MemComposition HartStateEquiv
  PmpEquiv Sv39EquivPmpScan StoreBuffer.

From RocqVMProofs.SailEquiv Require Import ScalarAccessDataPmaAccess.

Import ListNotations.
Open Scope Z_scope.

(** A single aligned store has the same source enqueue, PTW bus prefix,
    bytewise drain, and generated Sail result. *)
Theorem scalar_aligned_virtual_ram_store_agrees bcfg cfg translate cs priv tlb tlb'
    s s' rom ram (va : vaddr) (pa : paddr) (w : AccessWidth)
    (source : word64) ai attrs walk paging_trace translate_trace :
  let eff := effective_priv cs priv AccStore in
  let paged := translation_active cs eff in
  let mem := mkSailPhysicalMemory rom ram in
  let len := width_bytes w in
  let value := scalar_store_payload w source in
  let bytes := bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned value) in
  let buffer := sbuf_enqueue_bytes_aux pa bytes in
  let final_ram := mem_write_bytes ram pa bytes in
  is_aligned va w = true ->
  is_aligned pa w = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) (s, mem) paged (s, mem) paging_trace ->
  translate cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg)) walk ram ram ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) translate_trace ->
  scalar_data_pma_allows s' true pa (Z.of_nat len) ->
  pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  R_pmp cs s' ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len attrs) = None ->
  sail_physical_byte_range (vb_ram_base bcfg) (vb_ram_size bcfg) pa len = true ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s' = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa ->
  exists privilege_trace sail_writes,
    store_scalar_using translate cfg cs priv [] tlb va w (word_to_le_bytes w source) walk
      (StoreOk (sbuf_enqueue_bytes [] pa (word_to_le_bytes w source)) tlb') /\
    scalar_write_ranges translate cfg cs priv [] tlb
      (scalar_virtual_ranges paged va w) bytes walk (StoreOk buffer tlb') /\
    bus_txns_step (ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg)) walk ram ram /\
    bus_txns_step (ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg))
      (scalar_drain_txns buffer) ram final_ram /\
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) value
        (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Ok true)
      (s', mkSailPhysicalMemory rom final_ram)
      (privilege_trace ++ paging_trace ++ translate_trace ++ sail_writes).
Proof.
  intros eff paged mem len value bytes buffer final_ram Hva Hpa Hpriv Hpaging Hsource
    Hwalk Htranslate Hsail_pma Hpma Hram Hpmp Hlegal Hallowed Hrange Hnowrap
    Hhtif Hclint Hsig.
  assert (Hlen : (1 <= len <= 8)%nat) by (destruct w; cbv [len width_bytes]; lia).
  assert (Hwidth_range : range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) pa w = true).
  { unfold sail_physical_byte_range in Hrange. apply bool_decide_eq_true_1 in Hrange.
    unfold range_contains. apply bool_decide_true.
    destruct Hrange as [Hlo Hhi]. unfold width_bytes_Z in *. lia. }
  destruct (store_scalar_aligned_range_ram_effect translate cfg cs priv tlb va pa w tlb'
    walk ram (vb_ram_base bcfg) (vb_ram_size bcfg) attrs source
    Hva Hpa Hsource Hpma Hram Hallowed Hwidth_range Hnowrap)
    as [Hlegacy Hlegacy_bus].
  destruct (scalar_virtual_ram_store_range_agrees bcfg cfg translate cs priv tlb tlb'
    s s' rom ram va pa w (scalar_store_payload w source) ai attrs walk paging_trace
    translate_trace Hpriv (scalar_virtual_ranges_aligned va w paged Hva)
    Hpaging Hsource Htranslate Hsail_pma Hpma Hram Hpmp Hlegal Hallowed
    Hrange Hnowrap Hhtif Hclint Hsig)
    as (privilege_trace & sail_writes & Hvirtual & Hvirtual_bus & Hsail).
  assert (Hbytes : bytes = word_to_le_bytes w source).
  { unfold bytes, value. apply scalar_store_payload_agrees. }
  assert (Hbuffer : sbuf_enqueue_bytes [] pa (word_to_le_bytes w source) = buffer).
  { unfold buffer, sbuf_enqueue_bytes. rewrite app_nil_l, <- Hbytes. reflexivity. }
  assert (Hsourcebus : bus_txns_step
      (ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg))
      (scalar_drain_txns buffer) ram final_ram).
  { exact Hvirtual_bus. }
  exists privilege_trace, sail_writes.
  repeat split; try assumption.
Qed.
