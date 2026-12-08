(** * Generated narrow SIG faults for an arbitrary native payload *)
From Stdlib Require Import ZArith Lia Ring.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values TypeCasts Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan ScalarAccessExecuteStore
  ScalarAccessWriteBytes ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaTranslatedHighSigStoreRejectedChecked
  ScalarAccessOrdinaryTrapHandler ClockBridge PCBridge.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Lemma scalar_store_payload_zext w (data : mword (8 * width_bytes_Z w)) :
  scalar_store_payload w (zext64 data) = data.
Proof.
  assert (Hpositive : 0 < width_bytes_Z w) by (destruct w; reflexivity).
  unfold scalar_store_payload.
  replace (width_bytes_Z w * 8 - 1) with (8 * (0 + 1) * width_bytes_Z w - 1) by ring.
  change ((autocast (@subrange_vec_dec (8 * 8) (zext64 data)
      (8 * (0 + 1) * width_bytes_Z w - 1) (8 * 0 * width_bytes_Z w)) :
      mword (8 * width_bytes_Z w)) = data).
  rewrite (scalar_write_subrange_extract 8 (width_bytes_Z w) 0 (zext64 data) Hpositive).
  change (Z.to_N (8 * 0 * width_bytes_Z w)) with 0%N.
  unfold zext64. apply bv_eq. rewrite bv_extract_0_unsigned.
  rewrite bv_zero_extend_unsigned.
  - rewrite bv_wrap_small by apply bv_unsigned_in_range. reflexivity.
  - destruct w; vm_compute; intuition discriminate.
Qed.

Theorem sail_sig_translated_store_version_native_payload_rejected
    va w (data : mword (8 * width_bytes_Z w)) ai cs priv sys pre translated ttrans tpage :
  let pa := scalar_board_sig_version_write_pa_focused in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  w <> W4 ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tpage ->
  exists trace,
    sail_run handle
      (Sail.translate_and_write_value (ST.Virtaddr va) (width_bytes_Z w) data
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros pa mem eff ctx Hreject Hallow Hpriv Hgva Hid Hregions Hpmp Hlegal Htranslate Hpage.
  pose proof (sail_sig_translated_store_version_rejected va w (zext64 data) ai cs priv sys
    pre translated ttrans tpage Hreject Hallow Hpriv Hgva Hid Hregions Hpmp Hlegal Htranslate Hpage) as Hrun.
  now rewrite scalar_store_payload_zext in Hrun.
Qed.
