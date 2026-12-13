(** * Concrete routed execution and exact device mutation for translated FSW/FSD CLINT stores *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  HartStateEquiv FenceEquiv PmpEquiv Sv39EquivPmpScan Sv39EquivWalkRun Sv39EquivWalkBody ClintEquiv_Profile IrqEquivTimerProfile ScalarAccessPaging ScalarPagingProfilePreservation
  SatpModePreservation ScalarMstatusModePreservation ScalarAccessSourceTranslation ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessBridge
  ScalarAccessBoardExactPmaFpTranslatedClintStoreBody ScalarAccessSetupPmm
  ScalarAccessBoardClintHartFrame ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude
  BoardMmioTrace ScalarAccessBoardExactPmaTimerOutcome ScalarAccessFpLoadExecution ScalarAccessFpStoreExecution ScalarAccessBoardExactPmaBareDeviceStoreWidth ScalarAccessPointerMask
  ScalarAccessSourceBoardMacro SailBoardInputs SailIrqUpdate.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_aligned_fp_clint_store_route_with_entry_frame
    h sys fmt (imm : mword 12) (rs : reg_id) (src : freg_id)
    pa native walk tlb' pre :
  let w := scalar_fp_access_width fmt in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let value := read_freg h src in
  let txn := scalar_source_device_store_txn pa w value in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  is_aligned va w = true ->
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk
    (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w = Some native ->
  R_hart h pre ->
  R_clint_hart_zero (sys_clint sys) pre ->
  R_scalar_direct_translation_cache tlb pre ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa pre)) ('b"1") = true ->
  scalar_pmm_disabled pre eff ->
  scalar_exact_board_sv39_controls 0x80000000 pre ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) pre = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated written sys' ttrans trace,
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
      (pre, mem) Sail.RETIRE_SUCCESS (written, mem) trace /\
    R_hart (set_tlb h tlb') written /\
    R_scalar_direct_translation_cache tlb' written /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w value)
      (walk ++ [txn]) (StoreOk [] tlb') /\
    bus_txns_step bus (walk ++ [txn]) sys sys' /\
    scalar_exact_board_timer_effect sys txn sys' /\
    board_mmio_trace board [txn] = [txn] /\
    R_clint_hart_zero (sys_clint sys') written /\
    sys' = BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys')
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys) /\
    (forall r, r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
      ST.register_lookup r written = ST.register_lookup r translated) /\
    (forall r, r <> sail_tlb_reg ->
      ST.register_lookup r translated = ST.register_lookup r pre).
Proof.
  intros w cs priv tlb eff va value txn mem Halign Hstart Hend Htranslation Hram
    Hsingle Hallow Hnative Hhart Hclint Hcache Hpaging Hsatp Hstatus HS Hpmm Hcontrols Hid Hlegal.
  destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb' va pa AccStore walk sys
    Hsingle Htranslation Hram) as Hwalk.
  pose proof (scalar_paging_registers_from_hart h pre eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h pre (sys_rom sys)
    (sys_ram sys) AccStore va walk pa tlb' Hhart Hcache Hprofile Sv39PermStore
    (fun _ => Hukte) Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va pre (sys_ram sys)
      (scalar_exact_board_pte_pma_regions 0x80000000 0 pre Hsize Hpma)
      (R_hart_pmp _ _ Hhart) Hlegal Hhtif)
    Htranslation Hram)
    as (translated & ttrans & Htranslate & Hptw & Htranslated & Hdata_cache & Hframe).
  assert (Htranslated_id : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0).
  { rewrite Hframe by discriminate. exact Hid. }
  assert (Htranslated_pma : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hpma. }
  assert (Htranslated_clint : R_clint_hart_zero (sys_clint sys) translated).
  { destruct Hclint as [Hmsip Hcmp Htime]. constructor;
      rewrite Hframe by discriminate; assumption. }
  destruct (sail_scalar_is_vmem_active_board board mem cs eff pre Hprofile)
    as (tpage & Hpage).
  destruct (scalar_exact_board_clint_translated_aligned_store_success_pair_with_frame
    va pa w native value cs priv tlb tlb' walk sys sys pre translated mem tpage ttrans
    Halign Hstart Hend Htranslation Hwalk Hallow Hnative Htranslated_id Htranslated_pma
    (R_hart_pmp _ _ Htranslated) Hlegal Htranslated_clint Hpage Htranslate)
    as (written & sys' & t_write & Hstore & Hroute & Hwrite & Heffect & Hprojection
      & Hwritten_clint & Hsys & Hdevice_frame).
  destruct (sail_scalar_access_setup_from_pmm_profile board h pre mem true w rs imm
    Hhart Hstatus Hprofile HS Hpmm) as (t_info & t_addr & t_paging & Hinfo & Haddr & _).
  assert (Hbody : exists trace,
    sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
      (pre, mem) Sail.RETIRE_SUCCESS (written, mem) trace).
  { eapply scalar_exact_board_translated_aligned_fp_clint_store_body_from_addr;
      [exact Hhart | exact Hinfo | exact Haddr | exact Hwrite]. }
  destruct Hbody as (trace & Hexecute).
  assert (Hwritten_hart : R_hart (set_tlb h tlb') written).
  { eapply R_hart_frame_clint; [exact Htranslated|].
    intros r Htime Hcmp Hmsip. apply Hdevice_frame; assumption. }
  assert (Hwritten_cache : R_scalar_direct_translation_cache tlb' written).
  { eapply scalar_direct_cache_lookup_frame; [|exact Hdata_cache].
    apply Hdevice_frame; discriminate. }
  exists translated, written, sys', ttrans, trace.
  split; [exact Hptw|].
  split; [exact Hexecute|].
  split; [exact Hwritten_hart|].
  split; [exact Hwritten_cache|].
  split; [exact Hstore|].
  split; [exact Hroute|].
  split; [exact Heffect|].
  split; [exact Hprojection|].
  split; [exact Hwritten_clint|].
  split; [exact Hsys|].
  exact (conj Hdevice_frame Hframe).
Qed.

Theorem scalar_exact_board_translated_aligned_fp_clint_store_route
    h sys fmt (imm : mword 12) (rs : reg_id) (src : freg_id)
    pa native walk tlb' pre :
  let w := scalar_fp_access_width fmt in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let value := read_freg h src in
  let txn := scalar_source_device_store_txn pa w value in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  is_aligned va w = true ->
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk
    (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w = Some native ->
  R_hart h pre ->
  R_clint_hart_zero (sys_clint sys) pre ->
  R_scalar_direct_translation_cache tlb pre ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa pre)) ('b"1") = true ->
  scalar_pmm_disabled pre eff ->
  scalar_exact_board_sv39_controls 0x80000000 pre ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) pre = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated written sys' ttrans trace,
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
      (pre, mem) Sail.RETIRE_SUCCESS (written, mem) trace /\
    R_hart (set_tlb h tlb') written /\
    R_scalar_direct_translation_cache tlb' written /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w value)
      (walk ++ [txn]) (StoreOk [] tlb') /\
    bus_txns_step bus (walk ++ [txn]) sys sys' /\
    scalar_exact_board_timer_effect sys txn sys' /\
    board_mmio_trace board [txn] = [txn] /\
    R_clint_hart_zero (sys_clint sys') written /\
    sys' = BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys')
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys) /\
    (forall r, r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
      ST.register_lookup r written = ST.register_lookup r translated).
Proof.
  intros w cs priv tlb eff va value txn mem Halign Hstart Hend Htranslation Hram
    Hsingle Hallow Hnative Hhart Hclint Hcache Hpaging Hsatp Hstatus HS Hpmm Hcontrols Hid Hlegal.
  destruct (scalar_exact_board_translated_aligned_fp_clint_store_route_with_entry_frame
    h sys fmt imm rs src pa native walk tlb' pre Halign Hstart Hend Htranslation Hram
    Hsingle Hallow Hnative Hhart Hclint Hcache Hpaging Hsatp Hstatus HS Hpmm Hcontrols Hid Hlegal)
    as (translated & written & sys' & ttrans & trace & Hptw & Hexecute & Hwritten_hart &
      Hwritten_cache & Hstore & Hroute & Heffect & Hprojection & Hwritten_clint & Hsys & Hdevice_frame & _).
  exists translated, written, sys', ttrans, trace.
  split; [exact Hptw|].
  split; [exact Hexecute|].
  split; [exact Hwritten_hart|].
  split; [exact Hwritten_cache|].
  split; [exact Hstore|].
  split; [exact Hroute|].
  split; [exact Heffect|].
  split; [exact Hprojection|].
  split; [exact Hwritten_clint|].
  exact (conj Hsys Hdevice_frame).
Qed.
