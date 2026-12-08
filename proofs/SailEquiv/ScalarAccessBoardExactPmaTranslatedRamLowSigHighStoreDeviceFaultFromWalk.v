(** * A committed low RAM fragment followed by a rejected high SIG store *)
From Stdlib Require Import List ZArith Znumtheory Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus RamChunks HartStateEquiv PmpEquiv Sv39EquivPmpScan Sv39EquivWalkRun
  PCBridge ClockBridge FenceEquiv ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation ScalarAccessExecuteStore
  ScalarAccessDirectTranslationCache ScalarAccessOrdinaryTrapHandler ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessSourceBoardMacro BoardMmioTrace ScalarAccessBoardExactPmaTimerOutcome ClintEquiv_Profile
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreSplitDeviceFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreNativeDeviceFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedHighSigStorePermissionGeometry.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_ram_low_sig_high_store_device_fault_from_walks
    h sys s va pa len second walk_low walk_high tlb_mid tlb' (source : word64) :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let low_bytes := firstn len (word_to_le_bytes W8 source) in
  let buffer := sbuf_enqueue_bytes_aux pa low_bytes in
  let ram_mid := mem_write_bytes (sys_ram sys) pa low_bytes in
  let mem_mid := mkSailPhysicalMemory (sys_rom sys) ram_mid in
  let written := scalar_source_board_ram sys ram_mid in
  let high_va := fst second in
  let pa_high := scalar_board_sig_version_write_pa_focused in
  let w_high := scalar_uniform_width pa_high (snd second) in
  let value := le_bytes_to_word64 (firstn (width_bytes w_high) (firstn (snd second) (skipn len (word_to_le_bytes W8 source)))) in
  let txn := (BusStore pa_high w_high value, BusFault) in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) high_va in
  let bus_trace := walk_low ++ scalar_drain_txns buffer ++ walk_high ++ [txn] in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa tlb_mid) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
  translate_addr_direct cfg cs tlb_mid priv AccStore high_va walk_high (TransOk pa_high tlb') ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high (snd second) pma_mmio_attrs) = None ->
  w_high <> W4 ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk_low (sys_ram sys) (sys_ram sys) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk_high ram_mid ram_mid ->
  scalar_source_single_hart sys ->
  R_hart h s -> R_clint_hart_zero (sys_clint sys) s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h -> hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists mid high ttrans_low ttrans_high trace,
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (mid, mem) ttrans_low /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr high_va) (ST.Store ST.Data) (pmp_sail_priv eff))
      (mid, mem_mid) (Values.Ok (ST.Physaddr pa_high, ST.PBMT_PMA, tt)) (high, mem_mid) ttrans_high /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_low = walk_low /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_high = walk_high /\
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 source)
      (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg high, ctx, sail_pc high)))
      (high, mem_mid) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
      bus_trace (StoreFault ExcStoreAccessFault high_va [] tlb') /\
    bus_txns_step bus bus_trace sys written /\
    board_mmio_trace board bus_trace = [(BusStore pa_high w_high (mmio_store_word w_high value), BusFault)] /\
    R_hart (set_tlb h tlb') high /\
    R_scalar_direct_translation_cache tlb' high /\
    R_clint_hart_zero (sys_clint sys) high /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r high = ST.register_lookup r s).

Proof.
  intros cs priv tlb eff mem ai low_bytes buffer ram_mid mem_mid written high_va pa_high w_high
    value txn ctx bus_trace Hva Hactive Hplan Hlow Hallow_low Hrange_low Hhigh Hallow_high Hreject
    Hram_low Hram_high Hsingle Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal.
  destruct (scalar_paged_two_range_split va W8 len second Hplan) as (Hfirst & _ & Hsecond).
  assert (Hsize : (0 < snd second < 8)%nat).
  { pose proof (f_equal snd Hsecond) as Hlength.
    change (snd second = (8 - len)%nat) in Hlength.
    change (0 < Z.of_nat len < 8) in Hfirst.
    clear - Hlength Hfirst. lia. }
  unfold bus_trace, txn, value.
  destruct (scalar_sig_version_permitted_fragment_cases cs eff (snd second) Hsize Hallow_high)
    as [[_ Hword] | [[Hlength Hhalf] | [[Hlength | [Hlength | Hlength]] Hbyte]]].
  - exfalso. apply Hreject. exact Hword.
  - change (w_high = W2) in Hhalf. rewrite Hhalf.
    exact (scalar_exact_board_translated_ram_low_sig_high_store_native_device_fault_from_walks
      h sys s va pa len second W2 walk_low walk_high tlb_mid tlb' source
      Hva Hactive Hplan Hlength (or_intror eq_refl) Hlow Hallow_low Hrange_low Hhigh Hallow_high
      Hram_low Hram_high Hsingle Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal).
  - change (w_high = W1) in Hbyte. rewrite Hbyte.
    exact (scalar_exact_board_translated_ram_low_sig_high_store_native_device_fault_from_walks
      h sys s va pa len second W1 walk_low walk_high tlb_mid tlb' source
      Hva Hactive Hplan Hlength (or_introl eq_refl) Hlow Hallow_low Hrange_low Hhigh Hallow_high
      Hram_low Hram_high Hsingle Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal).
  - change (w_high = W1) in Hbyte. rewrite Hbyte.
    exact (scalar_exact_board_translated_ram_low_sig_high_store_split_device_fault_from_walks
      h sys s va pa len second 4%nat walk_low walk_high tlb_mid tlb' source
      Hva Hactive Hplan Hlength (or_introl eq_refl) Hlow Hallow_low Hrange_low Hhigh Hallow_high
      Hram_low Hram_high Hsingle Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal).
  - change (w_high = W1) in Hbyte. rewrite Hbyte.
    exact (scalar_exact_board_translated_ram_low_sig_high_store_split_device_fault_from_walks
      h sys s va pa len second 6%nat walk_low walk_high tlb_mid tlb' source
      Hva Hactive Hplan Hlength (or_intror eq_refl) Hlow Hallow_low Hrange_low Hhigh Hallow_high
      Hram_low Hram_high Hsingle Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal).
Qed.
