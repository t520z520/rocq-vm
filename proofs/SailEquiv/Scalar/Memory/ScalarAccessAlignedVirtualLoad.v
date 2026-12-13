(** * Aligned scalar RAM loads through both virtual entry points *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessReadRam ScalarAccessTranslatedRamRead ScalarAccessVirtualRead
  ScalarAccessSourceGeometry ScalarAccessSailPma MemComposition HartStateEquiv
  PmpEquiv Sv39EquivPmpScan.

From stdpp Require Import decidable.
From RocqVMProofs.SailEquiv Require Import RamChunks ScalarAccessAlignedRange ScalarAccessVirtualRamLoad.

From RocqVMProofs.SailEquiv Require Import ScalarAccessDataPmaAccess.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_virtual_ranges_aligned va w paged :
  is_aligned va w = true ->
  scalar_virtual_ranges paged va w = [(va, width_bytes w)].
Proof.
  intro Haligned. unfold is_aligned in Haligned.
  apply bool_decide_eq_true_1 in Haligned.
  unfold scalar_virtual_ranges.
  assert (Hroom : Z.of_nat (width_bytes w) <= 4096 - bv_unsigned va mod 4096).
  { pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)) as Hr.
    pose proof (Z.div_mod (bv_unsigned va) 4096 ltac:(lia)) as Hdiv.
    apply (proj1 (Z.mod_divide (bv_unsigned va) (Z.of_nat (width_bytes w)) ltac:(destruct w; cbv [width_bytes]; lia))) in Haligned.
    destruct Haligned as [q Hq]. destruct w; cbv [width_bytes] in *; lia. }
  rewrite (proj2 (Z.ltb_ge _ _) Hroom), andb_false_r. reflexivity.
Qed.

Theorem scalar_aligned_virtual_ram_load_agrees bcfg cfg translate cs priv tlb tlb'
    s s' rom ram (va : vaddr) (pa : paddr) (w : AccessWidth)
    ai attrs walk paging_trace translate_trace :
  let eff := effective_priv cs priv AccLoad in
  let paged := translation_active cs eff in
  let mem := mkSailPhysicalMemory rom ram in
  let len := width_bytes w in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let txn := ram_read_txn ram RData (pa, w) in
  is_aligned va w = true ->
  is_aligned pa w = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) (s, mem) paged (s, mem) paging_trace ->
  translate cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) walk ram ram ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) translate_trace ->
  scalar_data_pma_allows s' false pa (Z.of_nat len) ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  R_pmp cs s' ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len attrs) = None ->
  sail_physical_byte_range base size pa len = true ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s' = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa ->
  exists tr,
    load_scalar_using translate cfg cs priv [] tlb va w (walk ++ [txn])
      (LoadOk (mem_read_bytes ram pa len) tlb') /\
    bus_txns_step (ram_bus_step base size) (walk ++ [txn]) ram ram /\
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data)
        ai false false false)
      (s, mem) (Values.Ok (scalar_ram_read_payload ram pa len)) (s', mem) tr.
Proof.
  intros eff paged mem len base size txn Hva Hpa Hpriv Hpaging Hsource Hwalk Htranslate Hsail_pma Hpma Hram Hpmp Hlegal Hallowed Hrange Hnowrap Hhtif Hclint Hsig.
  assert (Hwidth_range : range_contains base size pa w = true) by exact Hrange.
  destruct (load_scalar_aligned_range_ram_source translate cfg cs priv tlb va pa w tlb'
    walk ram base size attrs Hva Hpa Hsource Hpma Hram Hallowed Hwidth_range) as [Hload Hread].
  destruct (scalar_virtual_ram_load_range_agrees bcfg cfg translate cs priv tlb tlb'
    s s' rom ram va pa w ai attrs walk paging_trace translate_trace Hpriv
    (scalar_virtual_ranges_aligned va w paged Hva) Hpaging Hsource Htranslate Hsail_pma
    Hpma Hram Hpmp Hlegal Hallowed Hrange Hnowrap Hhtif Hclint Hsig)
    as (reads & tpriv & treads & tpost & _ & _ & Hvirtual).
  eexists. split; [exact Hload|]. split; [|exact Hvirtual].
  eapply bus_txns_step_append; eassumption.
Qed.
