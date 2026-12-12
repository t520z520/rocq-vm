(** * Floating-point payloads reuse the aligned translated CLINT store body *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailScalarPhysicalBus ScalarAccessExecuteStore ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessVirtual.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

(** The FP width and low-bit payload are exactly the generic scalar store
    inputs consumed by the established translated CLINT body. *)
Theorem scalar_exact_board_fp_clint_translated_aligned_store_source
    pre translated written mem_pre mem_post va pa fmt (source : word64) ai paged
    tpage ttrans tea twrite :
  let w := scalar_fp_access_width fmt in
  is_aligned va w = true ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, mem_pre) paged (pre, mem_pre) tpage ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data)
    (ST.AccessInfo_eff_privilege ai))
    (pre, mem_pre) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt))
    (translated, mem_post) ttrans ->
  sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) (width_bytes_Z w)
    (ST.AccessInfo_eff_privilege ai) (ST.Store ST.Data) ST.PBMT_PMA false false false)
    (translated, mem_post) (Values.Ok tt) (translated, mem_post) tea ->
  sail_run handle (Sail.checked_mem_write (ST.Physaddr pa) (width_bytes_Z w)
    (scalar_store_payload w source) (ST.Store ST.Data) ST.PBMT_PMA
    (ST.AccessInfo_eff_privilege ai) tt false false false)
    (translated, mem_post) (Values.Ok true) (written, mem_post) twrite ->
  exists trace,
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w)
      (scalar_store_payload w source) (ST.Store ST.Data) ai false false false)
      (pre, mem_pre) (Values.Ok true) (written, mem_post) trace.
Proof.
  intros w Halign Hpage Htranslate Hea Hwrite.
  exact (scalar_exact_board_clint_translated_aligned_store_success_run
    pre translated written mem_pre mem_post va pa w source ai paged
    tpage ttrans tea twrite Halign Hpage Htranslate Hea Hwrite).
Qed.
