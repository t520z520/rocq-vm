(** * Tie the actual C.FSD execution to the translated CLINT-low/RAM-high route *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus MemComposition HartStateEquiv ScalarAccessSourceBoardMacro ScalarAccessPointerMask ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ClintEquiv_Profile ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaClintAlignedRejectedStoreSource ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighRamFromWalk Sv39EquivPmpScan ScalarAccessBoardExactPmaRamRange ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreFromWalk
  ScalarAccessBoardExactPmaFp64StoreWriteBridge ScalarAccessFpStoreExecution FloatEquiv_Freg SailRunDeterminism PmpEquiv IrqEquivTimerProfile ScalarAccessSetupPmm ScalarAccessVirtualEntry ScalarAccessBoardExactPmaFpTranslatedClintStoreBody.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem fp64_execute_from_virtual_write_success
    `{FloatOps} h entry mem written mem' (rs : reg_id) (src : freg_id)
    (imm : bv 12) trace :
  R_hart h entry ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) 8
      (ScalarAccessExecuteStore.scalar_store_payload W8 (read_freg h src))
      (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Ok true) (written, mem') trace ->
  exists full_trace,
    sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
      (entry, mem) Sail.RETIRE_SUCCESS (written, mem') full_trace.
Proof.
  intros Hhart Hvirtual.
  destruct (fp_rF_bits_runs reject_effects entry src) as (t_read & Hread).
  pose proof (R_hart_freg _ _ src Hhart) as Hfreg.
  change (read_freg h src = sail_fread2 entry src) in Hfreg.
  rewrite <- Hfreg in Hread.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hread) as Hphysical_read.
  eexists; cbn [scalar_sail_fp_store Sail.execute Sail.execute_STORE_FP].
  eapply sail_run_bind; [apply assert_true_run |].
  cbn beta. eapply sail_run_bind; [exact Hphysical_read |].
  cbn beta zeta. eapply sail_run_bind; [exact Hvirtual | constructor].
Qed.

(** The write trace extracted from the real FP macro is the same write trace
    routed by the checked two-walk provider.  Thus the fetched/executed FP
    store's final state is exactly the state produced by CLINT low commit,
    followed by the RAM high-fragment commit. *)
Theorem scalar_exact_board_fp64_clint_low_ram_high_execute_route `{FloatOps}
    h sys body (rs1 : reg_id) (src : freg_id) (imm : mword 12)
    va pa pa_high second walk_low walk_high tlb_mid tlb' outcome final execute_trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let high_va := fst second in
  let high_bytes := skipn 4 (word_to_le_bytes W8 (read_freg h src)) in
  let ram' := mem_write_bytes (sys_ram sys) pa_high high_bytes in
  va = bv_add (read_xreg h rs1) (sext64 imm) ->
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa tlb_mid) ->
  scalar_uniform_width pa 4%nat = W4 ->
  scalar_clint_window pa 4 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  translate_addr_direct cfg cs tlb_mid priv AccStore high_va walk_high
    (TransOk pa_high tlb') ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high 4 pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high 4 = true ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk_low (sys_ram sys) (sys_ram sys) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk_high (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  R_hart h body ->
  R_clint_hart_zero (sys_clint sys) body ->
  R_scalar_direct_translation_cache tlb body ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled body eff ->
  scalar_exact_board_sv39_controls 0x80000000 body ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs1 src))
    (body, mem) outcome final execute_trace ->
  outcome = Sail.RETIRE_SUCCESS ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
    ('b"1") = true ->
  exists high,
    outcome = Sail.RETIRE_SUCCESS /\
    final = (high, mkSailPhysicalMemory (sys_rom sys) ram').
Proof.
  intros cs priv tlb eff mem high_va high_bytes ram' Hva Halign Hactive Hplan
    Hlow Hwidth Hwindow Haccept Hallow Hhigh Hallow_high Hrange_high
    Hram_low Hram_high Hsingle Hhart Hclint Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hid Hlegal Hexecute Hret HMisa.
  pose proof (scalar_paging_registers_from_hart h body eff Hhart Hpaging Hsatp)
    as Hprofile.
  destruct (sail_scalar_access_setup_from_pmm_profile board h body mem true W8 rs1 imm
      Hhart Hstatus Hprofile HMisa Hpmm)
    as (t_info & t_addr & t_page & Hinfo & Haddress & Hpage).
  rewrite <- Hva in Haddress.
  destruct (scalar_exact_board_clint_translated_first_store_ram_high_from_walks
      h sys body va pa pa_high second walk_low walk_high tlb_mid tlb'
      (read_freg h src) Halign Hactive Hplan Hlow Hwidth Hwindow Haccept Hallow
      Hhigh Hallow_high Hrange_high Hram_low Hram_high Hsingle Hhart Hclint Hcache
      Hpaging Hsatp Hcontrols Hid Hlegal)
    as (translated & mid & route_high & ttrans_low & ttrans_high & route_trace
      & Htrans_low & Htrans_high & Hptw_low & Hptw_high & Hroute_write & _).
  unfold handle in Hinfo, Haddress, Hroute_write.
  assert (Hno_extra : forall T (error : ST.exception) st,
      handle T (SI.ExtraOutcome error) st = None).
  { intros T error [regs physical]. reflexivity. }
  pose proof (sail_vmem_write_explicit_success handle Hno_extra
      (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) 8
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
      (ST.Virtaddr va) (ScalarAccessExecuteStore.scalar_store_payload W8 (read_freg h src))
      (body, mem) (body, mem) (route_high, mkSailPhysicalMemory (sys_rom sys) ram')
      t_addr route_trace Haddress Hroute_write) as Hexplicit.
  assert (Hvirtual : sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) 8
      (ScalarAccessExecuteStore.scalar_store_payload W8 (read_freg h src)) (ST.Store ST.Data) false false false)
    (body, mem) (Values.Ok true) (route_high, mkSailPhysicalMemory (sys_rom sys) ram')
    (t_info ++ t_addr ++ route_trace)).
  { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|].
    cbn beta. exact Hexplicit. }
  destruct (fp64_execute_from_virtual_write_success
      h body mem route_high (mkSailPhysicalMemory (sys_rom sys) ram')
      rs1 src imm (t_info ++ t_addr ++ route_trace) Hhart Hvirtual)
    as (texecute & Hroute_execute).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexecute Hroute_execute)
    as (_ & Hfinal & _).
  exists route_high. split; [exact Hret|].
  rewrite Hfinal. reflexivity.
Qed.
