(** * Reflect actual compressed CLINT timer loads with a W8 source decode *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailScalarPhysicalBus SailPhysicalBus HartStateEquiv MachineRegisterEquiv ClintEquiv_Profile
  PCBridge ClockBridge FenceEquiv XRegBridge TryStepSuccess IrqEquivUpdateFull IrqEquivTimerProfile JumpAlignment
  ScalarAccessUpdateMip ScalarAccessDirectTranslationCache ScalarAccessFetchDataFrame ScalarAccessCounterGates ScalarAccessBoardTranslationProfile
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan BoardMmioTrace
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaLoadBoardFinishLength ScalarAccessBoardExactPmaCompressedLoadReflect
  ScalarAccessActiveRvcInversion RvcAddiComposition ScalarAccessRvcOrdinaryLoadDecode
  ScalarAccessBoardExactPmaTimerLoad ScalarAccessBoardExactPmaCompressedClintWideLoadData.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_compressed_w8_clint_load_active_reflects `{FloatOps}
    timer sys h s fetched step_no half tlb1 ic1 fetch_txns reentrant
    t_dispatch t_reenter t_fetch observed final trace :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let encoding := rvc_ordinary_load_encoding half in
  let instruction := rvc_load_instruction encoding in
  let w := rvc_load_width encoding in
  let rs := rvc_load_base encoding in
  let rd := rvc_load_destination encoding in
  let imm := rvc_load_offset encoding in
  let redirected := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, false, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let addr := scalar_board_clint_w8_load_address timer in
  let raw_value := scalar_board_clint_w8_load_value timer (sys_clint sys) in
  let bytes := word_to_le_bytes W8 raw_value in
  let value := le_bytes_to_sext64 W8 bytes in
  let txn := scalar_board_clint_w8_load_txn timer (sys_clint sys) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  rvc_ordinary_load_bits half ->
  w = W8 ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1) (ST.F_RVC half) tlb1 fetched t_fetch ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  hart_scalar_paging_profile h_read ->
  hart_satp_mode_legal h_read ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  va = addr ->
  eff = PrivM ->
  pmp_check (csr_pmp cs) eff addr W8 AccLoad = true ->
  sail_run handle (Sail.run_hart_active step_no) (sampled, mem) observed final trace ->
  fetch_instr_direct cfg h fetch_txns
    (FetchOk 2 (zext32 half) (Some (I_Load W8 true rd rs (sext64 imm))) tlb1 ic1) /\
  bus_txns_step ram_bus fetch_txns ram ram /\
  observed = ST.Step_Execute
    (ST.Retire_Success tt, active_rvc_redirect_info half sampled instruction redirected reentrant) /\
  final = (sail_xwrite entry rd value, mem) /\
  R_hart h_read entry /\ R_scalar_direct_translation_cache tlb1 entry /\
  sail_nextpc entry = bv_add_Z (hart_pc h) 2 /\
  scalar_fetch_data_reg_frame sampled entry /\
  load_scalar_using translate_addr_direct cfg cs priv [] tlb1 va W8 [txn] (LoadOk bytes tlb1) /\
  bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys /\
  board_mmio_trace board [txn] = [txn].
Proof.
  intros rom ram mem sampled entry h_read encoding instruction w rs rd imm redirected va cs priv eff
    addr raw_value bytes value txn Hboundary Hform Hw Hmatch Hdispatch Hreenter Hpaging Hsatp
    Hstatus Hpmm Hlegal Haddr Hmachine Hallow Hactive.
  pose proof Hmatch as (Hsource_fetch & Hfetch_bus & _ & Hsail_fetch & Hfetched & Hfetch_cache & Hfetch_frame).
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (HC : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg fetched) =
      Z_to_bv 1 1).
    change (ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa) in Hmisa.
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hfetched)).
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hhart)) in Hmisa.
    change (Sail._get_Misa_C (csr_misa (hart_csr h)) = Z_to_bv 1 1).
    rewrite Hmisa. apply bv_eq. reflexivity. }
  destruct (scalar_exact_board_compressed_data_entry h fetched tlb1 ic1 Hfetched Hfetch_cache)
    as (Hentry & Hcache & Hnext & Hlanding).
  assert (Hentry_frame : scalar_fetch_data_reg_frame sampled entry).
  { eapply scalar_fetch_data_reg_frame_trans with (s' := fetched).
    - intros r Htlb _. exact (Hfetch_frame r Htlb).
    - apply scalar_fetch_data_reg_frame_nextpc. }
  pose proof (scalar_board_sampled_data_register_frame s entry Hentry_frame) as Hframe.
  pose proof (scalar_board_controls_from_sampled_data_frame s entry Hentry_frame) as Hentry_controls.
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_controls Hpmm) as Hentry_pmm.
  assert (Hhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0).
  { rewrite (Hframe _) by (reflexivity || discriminate).
    exact (scalar_exact_boundary_mhartid _ _ _ _ Hboundary). }
  assert (Htable : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) entry =
      scalar_exact_board_pma_regions 0x80000000).
  { rewrite (Hframe _) by (reflexivity || discriminate).
    exact (scalar_exact_board_sv39_pma _ _ (scalar_exact_boundary_controls _ _ _ _ Hboundary)). }
  assert (Hclint : R_clint_hart_zero (sys_clint sys) entry).
  { destruct (scalar_exact_boundary_devices _ _ _ _ Hboundary) as [[Hmsip Hcmp Htime] _].
    constructor; rewrite (Hframe _) by (reflexivity || discriminate); assumption. }
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa entry))
    (MachineWord.N_to_word 1 1) = true).
  { unfold sail_r_misa in *. rewrite Hframe by (reflexivity || discriminate). rewrite Hmisa. reflexivity. }
  pose proof (scalar_paging_registers_from_hart h_read entry eff Hentry Hpaging Hsatp) as Hregs.
  destruct (rvc_ordinary_load_decode_execute_agrees reject_effects fetched half Hform HC)
    as (Hdecode & Hdecode_run & Hredirect).
  rewrite Hdecode in Hsource_fetch.
  change (fetch_instr_direct cfg h fetch_txns
    (FetchOk 2 (zext32 half) (Some (I_Load w true rd rs (sext64 imm))) tlb1 ic1)) in Hsource_fetch.
  rewrite Hw in Hsource_fetch.
  destruct (sail_run_hart_active_matched_rvc_redirect_execution_inversion board step_no
    sampled mem fetched half instruction redirected reentrant t_dispatch t_reenter t_fetch
    observed final trace HC Hdecode_run Hredirect Hdispatch Hreenter Hsail_fetch Hlanding Hactive)
    as (result & t_exec & Hexec & Hobs).
  change (sail_run handle (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) false (width_bytes_Z w))
    (entry, mem) result final t_exec) in Hexec.
  rewrite Hw in Hexec.
  destruct (scalar_exact_board_w8_clint_execute_load timer sys h_read entry rs rd imm
    Haddr Hmachine Hentry Hstatus Hregs HS Hentry_pmm Hhartid Hclint Htable Hlegal Hallow)
    as (expected & Hcanonical & Hsource_data & Hbus & Hmmio).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexec Hcanonical) as (Hretire & Hfinal & _).
  rewrite Hretire in Hobs.
  exact (conj Hsource_fetch (conj Hfetch_bus (conj Hobs (conj Hfinal (conj Hentry (conj Hcache
    (conj Hnext (conj Hentry_frame (conj Hsource_data (conj Hbus Hmmio)))))))))).
Qed.

Theorem scalar_exact_board_compressed_w8_timer_load_active_reflects `{FloatOps}
    timer sys h s fetched step_no half tlb1 ic1 fetch_txns reentrant
    t_dispatch t_reenter t_fetch observed final trace :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let encoding := rvc_ordinary_load_encoding half in
  let instruction := rvc_load_instruction encoding in
  let w := rvc_load_width encoding in
  let rs := rvc_load_base encoding in
  let rd := rvc_load_destination encoding in
  let imm := rvc_load_offset encoding in
  let redirected := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, false, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let addr := scalar_board_clint_timer_address timer in
  let raw_value := scalar_board_clint_timer_value timer (sys_clint sys) in
  let bytes := word_to_le_bytes W8 raw_value in
  let value := le_bytes_to_sext64 W8 bytes in
  let txn := (BusLoad addr W8 RData, BusOk raw_value) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  rvc_ordinary_load_bits half ->
  w = W8 ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1) (ST.F_RVC half) tlb1 fetched t_fetch ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  hart_scalar_paging_profile h_read ->
  hart_satp_mode_legal h_read ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  va = addr ->
  eff = PrivM ->
  pmp_check (csr_pmp cs) eff addr W8 AccLoad = true ->
  sail_run handle (Sail.run_hart_active step_no) (sampled, mem) observed final trace ->
  fetch_instr_direct cfg h fetch_txns
    (FetchOk 2 (zext32 half) (Some (I_Load W8 true rd rs (sext64 imm))) tlb1 ic1) /\
  bus_txns_step ram_bus fetch_txns ram ram /\
  observed = ST.Step_Execute
    (ST.Retire_Success tt, active_rvc_redirect_info half sampled instruction redirected reentrant) /\
  final = (sail_xwrite entry rd value, mem) /\
  R_hart h_read entry /\ R_scalar_direct_translation_cache tlb1 entry /\
  sail_nextpc entry = bv_add_Z (hart_pc h) 2 /\
  scalar_fetch_data_reg_frame sampled entry /\
  load_scalar_using translate_addr_direct cfg cs priv [] tlb1 va W8 [txn] (LoadOk bytes tlb1) /\
  bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys /\
  board_mmio_trace board [txn] = [txn].
Proof.
  exact (scalar_exact_board_compressed_w8_clint_load_active_reflects (Some timer)
    sys h s fetched step_no half tlb1 ic1 fetch_txns reentrant
    t_dispatch t_reenter t_fetch observed final trace).
Qed.
