(** * A paired single-fragment virtual scalar RAM store *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessTranslatedRamWrite ScalarAccessVirtualWrite
  ScalarAccessSourceGeometry ScalarAccessSailPma MemComposition HartStateEquiv
  PmpEquiv Sv39EquivPmpScan.

From RocqVMProofs.SailEquiv Require Import ScalarAccessDataPmaAccess.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_virtual_ram_store_range_agrees bcfg cfg translate cs priv tlb tlb'
    s s' rom ram (va : vaddr) (pa : paddr) (w : AccessWidth)
    (value : mword (8 * width_bytes_Z w)) ai attrs walk paging_trace translate_trace :
  let eff := effective_priv cs priv AccStore in
  let paged := translation_active cs eff in
  let mem := mkSailPhysicalMemory rom ram in
  let len := width_bytes w in
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  scalar_virtual_ranges paged va w = [(va, len)] ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) (s, mem) paged (s, mem) paging_trace ->
  translate cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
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
  let bytes := bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned value) in
  let buffer := sbuf_enqueue_bytes_aux pa bytes in
  let final_ram := mem_write_bytes ram pa bytes in
  exists privilege_trace sail_writes,
    scalar_write_ranges translate cfg cs priv [] tlb
      (scalar_virtual_ranges paged va w) bytes walk (StoreOk buffer tlb') /\
    bus_txns_step (ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg))
      (scalar_drain_txns buffer) ram final_ram /\
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) value
        (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Ok true)
      (s', mkSailPhysicalMemory rom final_ram)
      (privilege_trace ++ paging_trace ++ translate_trace ++ sail_writes).
Proof.
  intros eff paged mem len Hpriv Hranges Hpaging Hsource Htranslate Hsail_pma
    Hpma Hram Hpmp Hlegal Hallowed Hrange Hnowrap Hhtif Hclint Hsig bytes buffer final_ram.
  assert (Hlen : (1 <= len <= 8)%nat) by (destruct w; cbv [len width_bytes]; lia).
  destruct (scalar_translated_ram_store_range_agrees bcfg cfg translate cs priv tlb tlb'
    s s' rom ram va pa len value ai attrs walk translate_trace Hlen Hpriv Hsource Htranslate
    Hsail_pma Hpma Hram Hpmp Hlegal Hallowed Hrange Hnowrap Hhtif Hclint Hsig)
    as (sail_writes & Hstore & Hbus & Hwrite).
  destruct (sail_scalar_virtual_ranges_agree va paged w) as (first & second & Hsplit & Hplan).
  assert (Hsingle : (paged && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite Hranges in Hplan.
    destruct (paged && (0 <? second))%bool; [discriminate Hplan | reflexivity]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hread : exists privilege_trace,
    sail_run (sail_scalar_physical_effects bcfg) (ST.Defs.read_reg reg)
      (s, mem) current (s, mem) privilege_trace).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hread as [privilege_trace Hread].
  destruct (sail_vmem_write_addr_single_fragment (sail_scalar_physical_effects bcfg)
    ltac:(intros; destruct st; reflexivity) (ST.Virtaddr va) w ai value
    (s, mem) (s', mkSailPhysicalMemory rom final_ram) current paged first second
    privilege_trace paging_trace (translate_trace ++ sail_writes)
    Hread ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl
    Hsplit Hsingle Hpaging Hwrite) as (trace & Hvirtual & Htrace).
  exists privilege_trace, sail_writes. split; [now rewrite Hranges | split; [exact Hbus |]].
  now rewrite Htrace in Hvirtual.
Qed.
