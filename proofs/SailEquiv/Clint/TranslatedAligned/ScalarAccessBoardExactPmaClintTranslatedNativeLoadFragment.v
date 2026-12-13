(** * A generated CLINT data fragment after a successful address translation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus Sv39EquivPmpScan ClintEquiv_Profile
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAlignedLoadSuccessPhysical.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_clint_translated_native_load_fragment
    va pa w cs eff sys sys' s translated ai ttrans :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let mem' := mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') in
  let width := width_bytes_Z w in
  scalar_clint_window pa width ->
  Z.rem (bv_unsigned pa) width = 0 ->
  ~ scalar_clint_native_register_rejected pa w ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (ST.AccessInfo_eff_privilege ai))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem') ttrans ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys') translated ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  exists payload tread,
    sail_run handle
      (Sail.translate_and_read_value (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok (ST.Physaddr pa, payload)) (translated, mem') (ttrans ++ (tread ++ [])) /\
    sail_clint_transaction 0x02000000 0xC0000 (BusLoad pa w RData) (sys_clint sys') =
      (BusOk (bv_zero_extend 64 payload), sys_clint sys').
Proof.
  intros mem mem' width Hwindow Hrem Haccept Hpriv Htranslate Hhart Hclint Hregions Hpmp Hlegal Hallow.
  destruct (scalar_exact_board_clint_aligned_physical_load_success pa w cs eff sys' translated
    Hwindow Hrem Haccept Hhart Hclint Hregions Hpmp Hlegal Hallow)
    as (payload & tread & Hread & Hresponse).
  change (sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
    (ST.Physaddr pa) width false false false) (translated, mem') (Values.Ok payload)
    (translated, mem') tread) in Hread.
  rewrite <- Hpriv in Hread.
  exists payload, tread. split; [|exact Hresponse].
  unfold Sail.translate_and_read_value.
  eapply sail_run_bind with (tr1 := ttrans) (tr2 := tread ++ []); [exact Htranslate|].
  cbn beta iota zeta.
  eapply sail_run_bind with (tr1 := tread) (tr2 := []); [exact Hread|constructor].
Qed.
