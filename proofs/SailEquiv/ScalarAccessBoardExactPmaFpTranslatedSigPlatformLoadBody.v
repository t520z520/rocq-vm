(** * Generated FLW execution for the translated SIG platform register *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv FenceEquiv
  SailPostlude PmpEquiv ScalarAccessDirectTranslationCache ClintEquiv_Profile
  IrqEquivTimerProfile ScalarAccessVirtualEntry ScalarAccessFpLoadExecution
  ScalarAccessFpLoadRamBody ScalarAccessFpLoadValue FloatEquiv_Freg FloatEquiv_Dirty
  BoardMmioTrace ScalarAccessSourceBoardMacro ScalarAccessSetupPmm ScalarMstatusModePreservation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan ScalarAccessPointerMask ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaDataWalkRouteTotal ScalarAccessBoardExactPmaTranslatedRangePairLoadBody
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformLoadFromWalk
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformLoadBody.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_translated_aligned_sig_platform_flw_body
    h sys (imm : mword 12) (rs : reg_id) (rd : freg_id) walk tlb' :
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  is_aligned va W4 = true ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk scalar_sig_platform_load_pa tlb') ->
  pmp_check (csr_pmp cs) eff scalar_sig_platform_load_pa W4 AccLoad = true ->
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
    exists translated final trace,
      sail_run (sail_scalar_physical_effects board)
        (Sail.execute (scalar_sail_fp_load Fp32 imm rs rd))
        (body, mkSailPhysicalMemory (sys_rom sys) ram) Sail.RETIRE_SUCCESS
        (final, mkSailPhysicalMemory (sys_rom sys) ram) trace /\
      final = fp_dirty_fd (fp_write_freg translated rd (box_f32 (Z_to_bv 32 0))) /\
      R_hart (write_freg (set_tlb h tlb') rd (box_f32 (Z_to_bv 32 0))) final /\
      R_scalar_direct_translation_cache tlb' translated /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body) /\
      bus_txns_step (bus_route_step board (MasterHart 0))
        (walk ++ [scalar_sig_platform_load_txn]) sys sys.
Proof.
  intros va cs priv tlb eff ram Halign Hactive Hsource Hallow Hsingle Hram
    Hpaging Hsatp Hstatus Hlegal body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols.
  pose proof (scalar_exact_board_translated_aligned_sig_platform_load_body
    h sys imm rs walk tlb' Halign Hactive Hsource Hallow Hsingle Hram
    Hpaging Hsatp Hstatus Hlegal body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols)
    as (translated & bytes & txns & devices & ti & ta & tm & (-> & -> & _) & Hlen &
      Hinfo & Haddr & Hread & Hload & Hbus & Hdevice & Hrelated & Hcache' & Hframe).
  set (mem := mkSailPhysicalMemory (sys_rom sys) ram) in *.
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hexpl : sail_run (sail_scalar_physical_effects board)
    (Sail.vmem_read_explicit (ST.Regidx rs) (Sail.sign_extend' 64 imm) 4
      (ST.Load ST.Data) ai false false false)
    (body, mem) (Values.Ok (Z_to_bv 32 0)) (translated, mem) (ta ++ tm)).
  { eapply sail_vmem_read_explicit_success.
    - intros T e [regs physical]. reflexivity.
    - exact Haddr.
    - exact Hread. }
  assert (Hvread : sail_run (sail_scalar_physical_effects board)
    (Sail.vmem_read (ST.Regidx rs) (Sail.sign_extend' 64 imm) 4
      (ST.Load ST.Data) false false false)
    (body, mem) (Values.Ok (Z_to_bv 32 0)) (translated, mem) (ti ++ (ta ++ tm))).
  { unfold Sail.vmem_read. eapply sail_run_bind; [exact Hinfo | exact Hexpl]. }
  assert (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg translated) = false).
  { change (Sail.privLevel_is_virtual (ST.register_lookup SailPostlude.sail_priv_reg translated) = false).
    pose proof (R_hart_privilege _ _ Hrelated) as Hp.
    unfold R_privilege in Hp. rewrite Hp. change (Sail.privLevel_is_virtual (sail_privilege_of (hart_priv h)) = false).
    destruct (hart_priv h); reflexivity. }
  destruct (scalar_sail_fp_load_success_physical board mem body translated Fp32 imm rs rd _ _
    Hvread Hvirt) as (trace & Hexecute).
  exists translated, (fp_dirty_fd (fp_write_freg translated rd (box_f32 (Z_to_bv 32 0)))), trace.
  split; [exact Hexecute|]. split; [reflexivity|]. split.
  - exact (scalar_fp_load32_writeback_agrees (set_tlb h tlb') translated rd
      (word_to_le_bytes W4 scalar_sig_platform_load_value) Hrelated).
  - exact (conj Hcache' (conj Hframe Hbus)).
Qed.
