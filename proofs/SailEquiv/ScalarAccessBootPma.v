(** * PMA tables for the checked Sail boot configuration *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge InitHartEquiv
  ScalarAccessSailPma ScalarFetchPma Sv39EquivPtePma.

Import ListNotations.
Open Scope Z_scope.

Local Definition configured_pma kind cacheable coherent executable writable idempotent
    atomicity reservability cbo pte : ST.PMA :=
  {| ST.PMA_mem_type := kind;
     ST.PMA_cacheable := cacheable;
     ST.PMA_coherent := coherent;
     ST.PMA_executable := executable;
     ST.PMA_readable := true;
     ST.PMA_writable := writable;
     ST.PMA_read_idempotent := idempotent;
     ST.PMA_write_idempotent := idempotent;
     ST.PMA_misaligned_exceptions :=
       {| ST.PMAMisalignedExceptions_load_store := None;
          ST.PMAMisalignedExceptions_vector := None;
          ST.PMAMisalignedExceptions_amo := ST.AccessFault;
          ST.PMAMisalignedExceptions_lrsc := ST.AccessFault |};
     ST.PMA_atomic_support := atomicity;
     ST.PMA_reservability := reservability;
     ST.PMA_supports_cbo_zero := cbo;
     ST.PMA_supports_pte_read := pte;
     ST.PMA_supports_pte_write := pte;
     ST.PMA_misaligned_atomicity_granule_size_exp := 0;
     ST.PMA_vector_misaligned_atomicity_granule_size_exp := 0 |}.

Local Definition configured_pma_region base size attrs include_dt : ST.PMA_Region :=
  {| ST.PMA_Region_base := Z_to_bv 64 base;
     ST.PMA_Region_size := Z_to_bv 64 size;
     ST.PMA_Region_attributes := attrs;
     ST.PMA_Region_include_in_device_tree := include_dt |}.

(** The ROM, MMIO and RAM records loaded by `config/rocq-hart.json`. *)
Definition sail_rva20s64_pma_regions : list ST.PMA_Region :=
  [configured_pma_region 0x1000 0x1000
    (configured_pma ST.IOMemory true false false false true ST.AMONone ST.RsrvNone false false) false;
   configured_pma_region 0x02000000 0x10000000
    (configured_pma ST.IOMemory false true false true false ST.AMONone ST.RsrvNone false false) false;
   configured_pma_region 0x80000000 0x80000000
    (configured_pma ST.MainMemory true true true true true ST.AMOCASQ ST.RsrvEventual true true) true].

Theorem scalar_configured_pma_regions_agree :
  let regions := cfg_regions sail_rva20s64_platform in
  Forall2 R_scalar_pma_region regions sail_rva20s64_pma_regions /\
  Forall2 R_scalar_fetch_pma_region regions sail_rva20s64_pma_regions /\
  Forall2 R_pte_pma_region regions sail_rva20s64_pma_regions.
Proof.
  cbn beta zeta. split; [|split];
    repeat (first [constructor | reflexivity | vm_compute; reflexivity]).
Qed.

Theorem scalar_boot_pma_regions_agree entry dtb hid :
  let s := sail_boot_state sail_rva20s64_pma_regions entry dtb hid in
  let regions := ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s in
  Forall2 R_scalar_pma_region (cfg_regions sail_rva20s64_platform) regions /\
  Forall2 R_scalar_fetch_pma_region (cfg_regions sail_rva20s64_platform) regions /\
  R_pte_pma_regions sail_rva20s64_platform s.
Proof.
  intros s regions. assert (Hpma : regions = sail_rva20s64_pma_regions).
  { unfold regions, s, sail_boot_state, put_sail_pc, put_sail_nextpc.
    repeat rewrite register_lookup_set_other by reflexivity. apply register_lookup_set_same. }
  unfold R_pte_pma_regions. fold regions. rewrite Hpma. exact scalar_configured_pma_regions_agree.
Qed.

Theorem scalar_boot_pma_preserved_by_translation entry dtb hid s' :
  let s := sail_boot_state sail_rva20s64_pma_regions entry dtb hid in
  (forall r, r <> ST.R_vector_64_option_TLB_Entry ST.tlb ->
    ST.register_lookup r s' = ST.register_lookup r s) ->
  let regions := ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s' in
  Forall2 R_scalar_pma_region (cfg_regions sail_rva20s64_platform) regions /\
  Forall2 R_scalar_fetch_pma_region (cfg_regions sail_rva20s64_platform) regions /\
  R_pte_pma_regions sail_rva20s64_platform s'.
Proof.
  intros s Hframe regions. unfold R_pte_pma_regions. fold regions.
  unfold regions. rewrite Hframe by discriminate. exact (scalar_boot_pma_regions_agree entry dtb hid).
Qed.
