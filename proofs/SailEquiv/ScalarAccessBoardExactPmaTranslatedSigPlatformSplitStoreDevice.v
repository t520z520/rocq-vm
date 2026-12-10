(** * A SIG platform split store retains accepted signal updates after the second word faults *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan
  ScalarAccessBoardExactPma ScalarAccessPmaRangeComposition ScalarAccessWriteLoop
  ScalarAccessExecuteStore ScalarAccessBoardExactPmaBareDeviceStore
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardExactPmaSigPlatformStoreTotal
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultMmio
  ScalarAccessBoardExactPmaTranslatedSigPlatformSplitStorePhysical
  SigEquiv IrqEquivTimerProfile.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition pa := scalar_board_sig_platform_write_pa_focused.
Local Definition high := bv_add_Z pa 4.

Local Lemma scalar_sig_platform_split_writable sys s addr :
  addr = pa \/ addr = high ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  exists trace, sail_run handle (Sail.within_mmio_writable (ST.Physaddr addr) 4)
    (s, mem) true (s, mem) trace.
Proof.
  intros Haddr Hid mem. eexists. unfold Sail.within_mmio_writable, ST.Defs.or_boolM.
  change (Sail.get_config_rvfi tt) with false.
  eapply sail_run_bind with (v := false).
  - unfold Sail.within_clint.
    change (ST.not Sail.plat_have_clint) with false.
    eapply SailRunNext; [reflexivity|]. cbn beta iota zeta. rewrite Hid.
    destruct Haddr as [-> | ->]; constructor.
  - cbn beta iota zeta.
    assert (Hsig : Sail.within_sig (ST.Physaddr addr) 4 = ST.returnM true)
      by (destruct Haddr as [-> | ->]; reflexivity).
    rewrite Hsig. eapply sail_run_bind with (v := true); constructor.
Qed.

Theorem scalar_exact_board_translated_sig_platform_split_store_device
    (source : word64) cs priv sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  let payload := scalar_store_payload W4 source in
  let update := sail_sig_platform_write (sys_sig sys) (zext64 payload) in
  let fault := match update with Some _ => high | None => pa end in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff high W4 AccStore = true ->
  R_sail_sig (sys_sig sys) s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) (MachineWord.N_to_word 1 1) = true ->
  exists written tea twrite,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 8 ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) 8 (scalar_store_payload W8 source)
      ps (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt)) (written, mem) twrite /\
    (match update with Some sig => R_sail_sig sig written | None => written = s end) /\
    (forall r,
      r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
      r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
      ST.register_lookup r written = ST.register_lookup r s).
Proof.
  intros mem eff ps payload update fault Hid Hregions Hpmp Hlegal Hlo Hhi Hsig Hmisa.
  destruct (scalar_sig_platform_word_runs payload (sys_sig sys) s Hsig Hmisa)
    as (written & tfirst & Hfirst & Hsignals & Hframe).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hfirst) as Hphysical.
  assert (Hdata : @scalar_write_chunk 8 4 (scalar_store_payload W8 source) 0 = payload).
  { unfold payload. rewrite scalar_device_store_payload_w8. reflexivity. }
  set (first := match update with
      | Some _ => Values.Ok true
      | None => Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)
      end).
  assert (Hfirst_data : exists trace, sail_run handle
    (Sail.mmio_write (ST.Physaddr pa) 4 (@scalar_write_chunk 8 4 (scalar_store_payload W8 source) 0))
    (s, mem) first (written, mem) trace).
  { rewrite Hdata. now exists tfirst. }
  assert (Hcontinue : match first with
    | Values.Err first_fault => first_fault = (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt)
    | Values.Ok first_ok => first_ok = true /\ R_pmp cs written /\
      exists tmmio twrite,
        sail_run handle (Sail.within_mmio_writable (ST.Physaddr high) 4)
          (written, mem) true (written, mem) tmmio /\
        sail_run handle (Sail.mmio_write (ST.Physaddr high) 4
          (@scalar_write_chunk 8 4 (scalar_store_payload W8 source) 1))
          (written, mem) (Values.Err (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt)) (written, mem) twrite
    end).
  { unfold first, fault. destruct update.
    - split; [reflexivity|]. split.
      + destruct Hpmp as [Hcfg Haddr]. constructor; intro i; unfold sail_pmpcfg_at, sail_pmpaddr_at in *;
          rewrite Hframe by discriminate; auto.
      + assert (Hid' : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) written = Z_to_bv 64 0).
        { rewrite Hframe by discriminate. exact Hid. }
        exact (scalar_exact_board_translated_aligned_sig_store_rejected_mmio high W4
          (@scalar_write_chunk 8 4 (scalar_store_payload W8 source) 1) sys written eq_refl eq_refl Hid').
    - reflexivity. }
  destruct (scalar_exact_board_translated_sig_platform_split_store_physical source cs priv sys s
    written fault first Hregions Hpmp Hlegal Hlo Hhi
    (fun addr Haddr => scalar_sig_platform_split_writable sys s addr Haddr Hid)
    Hfirst_data Hcontinue) as (tea & twrite & Hea & Hwrite).
  exists written, tea, twrite. exact (conj Hea (conj Hwrite (conj Hsignals Hframe))).
Qed.
