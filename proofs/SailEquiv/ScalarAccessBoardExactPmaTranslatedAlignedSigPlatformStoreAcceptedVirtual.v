(** * Generated translated execution of any admitted SIG platform store *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  HartStateEquiv PmpEquiv Sv39EquivPmpScan ScalarAccessPmaRangeComposition
  ScalarAccessBoardExactPma ScalarAccessExecuteStore ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaCheckedMmioStoreAt ScalarAccessBoardExactPmaSigPlatformStoreAccepted
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessVirtual SigEquiv IrqEquivTimerProfile.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition pa : paddr := scalar_board_sig_platform_write_pa_focused.

Theorem sail_sig_translated_aligned_platform_store_accepted va (source : word64)
    sig' cs priv sys pre translated ai ttrans tpage :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  is_aligned va W4 = true ->
  sail_sig_platform_write (sys_sig sys) (zext64 (scalar_store_payload W4 source)) = Some sig' ->
  R_sail_sig (sys_sig sys) translated ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa translated)) ('b"1") = true ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, mem) true (pre, mem) tpage ->
  exists written trace,
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) 4 (scalar_store_payload W4 source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Ok true) (written, mem) trace /\
    R_sail_sig sig' written /\
    (forall r,
      r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
      r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
      ST.register_lookup r written = ST.register_lookup r translated).
Proof.
  intros mem eff Halign Hword Hsig Hallow Hpriv Hid Hregions Hsupervisor Hpmp Hlegal Htranslate Hpage.
  assert (Hmmio : exists trace, sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 4)
      (translated, mem) true (translated, mem) trace).
  { eexists. unfold Sail.within_mmio_writable, ST.Defs.or_boolM.
    change (Sail.get_config_rvfi tt) with false.
    eapply sail_run_bind with (v := false).
    - unfold Sail.within_clint.
      change (ST.not Sail.plat_have_clint) with false.
      eapply SailRunNext; [reflexivity|]. cbn beta iota zeta. rewrite Hid. constructor.
    - cbn beta iota zeta.
      change (Sail.within_sig (ST.Physaddr pa) 4) with (ST.returnM true).
      eapply sail_run_bind with (v := true); constructor. }
  destruct (scalar_sig_platform_accepted_word_runs (scalar_store_payload W4 source)
    (sys_sig sys) sig' translated Hword Hsig Hsupervisor)
    as (written & tdevice & Hdevice & Hwritten & Hframe).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hdevice) as Hphysical.
  assert (Hwrite : exists trace,
    sail_run handle (Sail.mmio_write (ST.Physaddr pa) 4 (scalar_store_payload W4 source))
      (translated, mem) (Values.Ok true) (written, mem) trace).
  { now exists tdevice. }
  destruct (scalar_exact_board_checked_mmio_store_success_at pa W4 source cs priv sys translated written
    ltac:(reflexivity) ltac:(reflexivity) Hmmio Hregions Hpmp Hlegal Hallow Hwrite)
    as (tea & tchecked & Hea & Hchecked).
  fold eff mem in Hea, Hchecked. rewrite <- Hpriv in Hea, Hchecked.
  destruct (scalar_exact_board_clint_translated_aligned_store_success_run
    pre translated written mem mem va pa W4 source ai true tpage ttrans tea tchecked
    Halign Hpage Htranslate Hea Hchecked) as (trace & Hrun).
  exists written, trace. exact (conj Hrun (conj Hwritten Hframe)).
Qed.
