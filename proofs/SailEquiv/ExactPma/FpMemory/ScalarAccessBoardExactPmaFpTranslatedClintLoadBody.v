(** * Generated FLW and FLD execution for translated CLINT reads *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv FenceEquiv
  SailPostlude PmpEquiv ScalarAccessDirectTranslationCache ClintEquiv_Profile
  IrqEquivTimerProfile ScalarAccessVirtualEntry ScalarAccessFpLoadExecution
  ScalarAccessFpLoadRamBody ScalarAccessFpLoadValue FloatEquiv_Freg FloatEquiv_Dirty
  BoardMmioTrace ScalarAccessSourceBoardMacro ScalarAccessSetupPmm ScalarMstatusModePreservation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan ScalarAccessPointerMask ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaDataWalkRouteTotal ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardExactPmaTranslatedRangePairLoadBody
  ScalarAccessBoardExactPmaClintTranslatedAlignedLoadSuccessSetup
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaFpSplitLoadBody.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_translated_aligned_fp_clint_load_body
    h sys fmt (imm : mword 12) (rs : reg_id) (rd : freg_id) pa walk tlb' :
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  scalar_clint_window pa (width_bytes_Z w) ->
  ~ scalar_clint_native_register_rejected pa w ->
  is_aligned va w = true ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  scalar_source_single_hart sys ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  forall body,
    R_hart h body ->
    R_scalar_direct_translation_cache tlb body ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
      (MachineWord.N_to_word 1 1) = true ->
    scalar_pmm_disabled body eff ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0 ->
    R_clint_hart_zero (sys_clint sys) body ->
    scalar_exact_board_sv39_controls 0x80000000 body ->
    exists translated v trace,
      let bytes := word_to_le_bytes w v in
      let value := scalar_fp_load_bytes_value fmt bytes in
      let final := fp_dirty_fd (fp_write_freg translated rd value) in
      let response := (BusLoad pa w RData, BusOk v) in
      sail_run (sail_scalar_physical_effects board)
        (Sail.execute (scalar_sail_fp_load fmt imm rs rd))
        (body, mem) Sail.RETIRE_SUCCESS (final, mem) trace /\
      R_hart (write_freg (set_tlb h tlb') rd value) final /\
      R_scalar_direct_translation_cache tlb' translated /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body) /\
      load_scalar_using translate_addr_direct cfg cs priv [] tlb va w
        (walk ++ [response]) (LoadOk bytes tlb') /\
      bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ [response]) sys sys /\
      board_mmio_trace board (walk ++ [response]) = [response].
Proof.
  intros w va cs priv tlb eff ram mem Hwindow Haccept Halign Hactive Hsource Hallow
    Hsingle Hram Hpaging Hsatp Hstatus Hlegal body Hhart Hcache HS Hpmm Hhartid Hclint
    [Hregions Hhtif Huser Hsse Hpbmt].
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb' va pa AccLoad walk sys
    Hsingle Hsource Hram) as Hroute.
  destruct (scalar_exact_board_clint_aligned_paged_load_setup
    h sys body w imm rs pa walk tlb' Hwindow Haccept Halign Hactive Hsource Hram Hroute
    Hhart Hclint Hcache Hpaging Hsatp Hstatus HS Hpmm Hhartid Hregions Hhtif
    (fun _ => Huser) Hsse Hpbmt Hlegal Hallow)
    as (translated & v & ti & ta & tm & Hinfo & Haddr & Hread & Hload & Hbus &
      Hprojection & Hresponse & Hrelated & Hcache' & Hframe).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  set (bytes := word_to_le_bytes w v).
  set (payload := Z_to_bv (Z.to_N (8 * width_bytes_Z w)) (little_endian_to_bv 8 bytes)).
  assert (Hexpl : sail_run (sail_scalar_physical_effects board)
    (Sail.vmem_read_explicit (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) ai false false false)
    (body, mem) (Values.Ok payload) (translated, mem) (ta ++ tm)).
  { eapply sail_vmem_read_explicit_success.
    - intros T e [regs physical]. reflexivity.
    - exact Haddr.
    - exact Hread. }
  assert (Hvread : sail_run (sail_scalar_physical_effects board)
    (Sail.vmem_read (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) false false false)
    (body, mem) (Values.Ok payload) (translated, mem) (ti ++ (ta ++ tm))).
  { unfold Sail.vmem_read. eapply sail_run_bind; [exact Hinfo | exact Hexpl]. }
  destruct (scalar_exact_board_fp_load_body_from_bytes
    (set_tlb h tlb') body translated mem fmt imm rs rd bytes _ (length_word_to_le_bytes w v)
    Hrelated Hvread) as (trace & Hexecute & Hfinal).
  exists translated, v, trace.
  exact (conj Hexecute (conj Hfinal (conj Hcache' (conj Hframe
    (conj Hload (conj Hbus Hprojection)))))).
Qed.
