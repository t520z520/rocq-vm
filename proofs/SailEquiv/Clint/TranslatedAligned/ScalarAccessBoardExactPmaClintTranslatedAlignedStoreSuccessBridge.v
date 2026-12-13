(** * Paired aligned translated CLINT store retirements *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan RamChunks SailIrqUpdate ClintEquiv_Profile
  ScalarAccessExecuteStore ScalarAccessTranslatedAlignment ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaClintApertureEdges ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaBareDeviceStoreWidth ScalarAccessBoardExactPmaClintTranslatedAlignedStore
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessDevice
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessPhysical
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessVirtual.

From RocqVMProofs.SailEquiv Require Import BoardMmioTrace ScalarAccessBoardExactPmaTimerOutcome.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_aligned_store_success_pair_with_frame
    va pa w native (source : word64) cs priv tlb tlb' walk sys sys_walk pre translated mem_pre tpage ttrans :
  let mem := mkSailPhysicalMemory (sys_rom sys_walk) (sys_ram sys_walk) in
  let eff := effective_priv cs priv AccStore in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let paged := translation_active cs eff in
  let txn := scalar_source_device_store_txn pa w source in
  is_aligned va w = true ->
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys_walk ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w = Some native ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  R_clint_hart_zero (sys_clint sys_walk) translated ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, mem_pre) paged (pre, mem_pre) tpage ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem_pre) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  exists written sys' trace,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
      (walk ++ [txn]) (StoreOk [] tlb') /\
    bus_txns_step bus (walk ++ [txn]) sys sys' /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) (scalar_store_payload w source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem_pre) (Values.Ok true) (written, mem) trace /\
    scalar_exact_board_timer_effect sys_walk txn sys' /\
    board_mmio_trace board [txn] = [txn] /\
    R_clint_hart_zero (sys_clint sys') written /\
    sys' = BuildSysState (sys_harts sys_walk) (sys_rom sys_walk) (sys_ram sys_walk) (sys_clint sys')
      (sys_plic sys_walk) (sys_uart sys_walk) (sys_blk sys_walk) (sys_sig sys_walk) /\
    (forall r, r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
      ST.register_lookup r written = ST.register_lookup r translated).
Proof.
  intros mem eff ai paged txn Hva Hstart Hend Htranslation Hwalk
    Hallow Hdecode Hhart Hregions Hpmp Hlegal Hclint Hpage Htranslate.
  pose proof (translate_addr_direct_success_preserves_alignment cfg cs tlb priv AccStore va walk pa tlb' w
    Htranslation Hva) as Hpa.
  assert (Hwidth : 0 < width_bytes_Z w) by (destruct w; reflexivity).
  assert (Hwindow : scalar_clint_window pa (width_bytes_Z w)).
  { destruct (scalar_clint_aperture_intersection_cases pa (width_bytes_Z w) Hwidth Hstart Hend)
      as [Hinside | Hedge]; [exact Hinside|].
    pose proof (scalar_clint_aperture_edge_crossing_unaligned pa w Hedge) as Hbad.
    congruence. }
  assert (Hrem : Z.rem (bv_unsigned pa) (width_bytes_Z w) = 0).
  { rewrite Z.rem_mod_nonneg.
    - unfold is_aligned in Hpa. exact (bool_decide_eq_true_1 _ Hpa).
    - pose proof (bv_unsigned_in_range 64 pa); lia.
    - exact Hwidth. }
  destruct (scalar_exact_board_clint_native_window_store_device_with_frame pa w native source sys_walk translated
    Hwindow Hdecode Hhart Hclint) as (written & sys' & tdevice & Hdevice & Hroute & Heffect & Hproject & Hstate & Hsys & Hframe).
  destruct (scalar_exact_board_clint_native_window_checked_store_success pa w source cs priv sys_walk translated written
    Hwindow Hrem Hhart Hregions Hpmp Hlegal Hallow (ex_intro _ tdevice Hdevice))
    as (tea & twrite & Hea & Hwrite).
  destruct (scalar_exact_board_clint_translated_aligned_store_success_run pre translated written
    mem_pre mem va pa w source ai paged tpage ttrans tea twrite Hva Hpage Htranslate Hea Hwrite)
    as (trace & Hrun).
  pose proof (scalar_exact_board_clint_translated_aligned_store va pa w source cs priv tlb tlb' walk sys sys_walk
    Hva Hstart Hend Htranslation Hwalk) as Hsource.
  cbv beta iota zeta in Hsource.
  fold eff in Hsource. rewrite Hallow, Hdecode in Hsource.
  exists written, sys', trace. split.
  - exact (proj1 Hsource).
  - split; [|exact (conj Hrun (conj Heffect (conj Hproject (conj Hstate (conj Hsys Hframe)))))].
    eapply bus_txns_step_append; [exact Hwalk|].
    econstructor; [exact Hroute|constructor].
Qed.

Theorem scalar_exact_board_clint_translated_aligned_store_success_pair
    va pa w native (source : word64) cs priv tlb tlb' walk sys sys_walk pre translated mem_pre tpage ttrans :
  let mem := mkSailPhysicalMemory (sys_rom sys_walk) (sys_ram sys_walk) in
  let eff := effective_priv cs priv AccStore in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let paged := translation_active cs eff in
  let txn := scalar_source_device_store_txn pa w source in
  is_aligned va w = true ->
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys_walk ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w = Some native ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  R_clint_hart_zero (sys_clint sys_walk) translated ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, mem_pre) paged (pre, mem_pre) tpage ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem_pre) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  exists written sys' trace,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
      (walk ++ [txn]) (StoreOk [] tlb') /\
    bus_txns_step bus (walk ++ [txn]) sys sys' /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) (scalar_store_payload w source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem_pre) (Values.Ok true) (written, mem) trace /\
    R_clint_hart_zero (sys_clint sys') written.
Proof.
  intros mem eff ai paged txn Hva Hstart Hend Htranslation Hwalk
    Hallow Hdecode Hhart Hregions Hpmp Hlegal Hclint Hpage Htranslate.
  destruct (scalar_exact_board_clint_translated_aligned_store_success_pair_with_frame
    va pa w native source cs priv tlb tlb' walk sys sys_walk pre translated mem_pre tpage ttrans
    Hva Hstart Hend Htranslation Hwalk Hallow Hdecode Hhart Hregions Hpmp Hlegal Hclint
    Hpage Htranslate) as (written & sys' & trace & Hstore & Hroute & Hrun & _ & _ & Hstate & _).
  exists written, sys', trace. exact (conj Hstore (conj Hroute (conj Hrun Hstate))).
Qed.
