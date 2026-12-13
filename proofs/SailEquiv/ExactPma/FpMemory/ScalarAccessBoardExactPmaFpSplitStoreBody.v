(** * Reflect an exact-board split floating-point store into the two source fragments *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv FenceEquiv
  ScalarAccessPointerMask ScalarMstatusModePreservation ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslationReflect Sv39EquivPmpScan
  ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad ScalarAccessAlignedRange ScalarAccessTranslatedAlignment
  ScalarAccessBoardExactPmaRamRange MemComposition
  ScalarAccessExecuteStore ScalarAccessStoreMacro ScalarAccessVirtualWriteInversion
  ScalarAccessBoardExactPmaStoreSetupInversion ScalarAccessExecuteStoreInversion
  ScalarAccessFpStoreExecution ScalarAccessFpStoreInversion ScalarAccessFpLoadExecution
  FloatEquiv_Freg SailRunDeterminism ScalarAccessPmaRangeComposition
  ScalarAccessBoardExactPmaStoreFragmentWriteReflect
  ScalarAccessBoardExactPmaStoreFragmentFromRamBase ScalarAccessActiveBaseInversion ActiveOpImm PCBridge ClockBridge.

Import ListNotations.
Open Scope Z_scope.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaSplitStoreExecuteReflect
  ScalarAccessBoardExactPmaSplitStoreWriteReflect.

Theorem scalar_exact_board_fp_split_store_execute_reflects
    h body rom ram fmt (rs1 : reg_id) (src : freg_id) (imm : mword 12) first outcome final trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let w := scalar_fp_access_width fmt in
  let len := width_bytes w in
  let bytes := word_to_le_bytes w (read_freg h src) in
  R_hart h body ->
  R_scalar_direct_translation_cache (hart_tlb h) body ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled body eff ->
  scalar_exact_board_sv39_controls 0x80000000 body ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  0 < first < width_bytes_Z w ->
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
    ST.returnM (first, width_bytes_Z w - first) ->
  translation_active cs eff = true ->
  scalar_exact_board_split_store_ram_base h ram va first bytes ->
  sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs1 src))
    (body, mem) outcome final trace ->
  (outcome = Sail.RETIRE_SUCCESS /\
    scalar_exact_board_split_store_reflection 0x80000000 h body rom ram va w first bytes final) \/
  (exists error t_virtual,
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs1) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
        (scalar_store_payload w (read_freg h src)) (ST.Store ST.Data) false false false)
      (body, mem) (Values.Err error) final t_virtual /\ outcome = error).
Proof.
  intros board cfg handle bus cs priv eff va mem w len bytes Hhart Hcache Hpaging Hsatp Hstatus
    Hpmm Hcontrols Hlegal Hbounds Hsplit Hactive Hcontained Hrun.
  assert (Hno_extra : forall T (error : ST.exception) st, handle T (SI.ExtraOutcome error) st = None).
  { intros T error [regs memory]. reflexivity. }
  destruct (scalar_sail_fp_store_run_inversion handle Hno_extra fmt imm rs1 src
    (body, mem) outcome final trace Hrun)
    as (value & read_state & result & t_source & t_virtual & Hfread & Hvirtual & Houtcome & _).
  destruct (fp_rF_bits_runs reject_effects body src) as (t_expected & Hexpected).
  pose proof (R_hart_freg _ _ src Hhart) as Hfreg.
  change (read_freg h src = sail_fread2 body src) in Hfreg.
  rewrite <- Hfreg in Hexpected.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexpected) as Hexpected_board.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hfread Hexpected_board)
    as (-> & -> & _).
  set (data := scalar_store_payload w (read_freg h src)) in *.
  change (sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      data (ST.Store ST.Data) false false false)
    (body, mem) result final t_virtual) in Hvirtual.
  destruct result as [stored|error].
  2: right; now exists error, t_virtual.
  left.
  destruct (sail_vmem_write_success_inversion handle Hno_extra
    (ST.Regidx rs1) (Sail.sign_extend' 64 imm) (width_bytes_Z w) data (body, mem) final t_virtual
    stored Hvirtual) as (actual_info & configured & actual_va & addressed & t_info & t_addr
    & t_write & Hinfo & Haddr & Hwrite & _).
  destruct (sail_exact_board_store_setup_inversion 0x80000000 h body mem w rs1 imm
    actual_info (ST.Ext_DataAddr_OK actual_va) configured addressed t_info t_addr
    Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr)
    as (Hai & Hconfigured & Hvalue & Haddressed & _).
  subst actual_info configured addressed.
  injection Hvalue as Hva. fold va in Hva. subst actual_va.
  set (info := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}) in *.
  assert (Hbytes : bv_to_little_endian (width_bytes_Z w) 8 (bv_unsigned data) = bytes).
  { exact (scalar_store_payload_agrees w (read_freg h src)). }
  destruct Hcontained as (Hlow & Hhigh).
  destruct (scalar_exact_board_split_store_write_reflects_reported
    0x80000000 h body rom ram va w info first data stored final t_write ltac:(lia)
    Hbounds Hsplit Hactive Hhart Hcache Hpaging Hsatp Hcontrols Hlegal eq_refl
    Hlow ltac:(rewrite Hbytes; exact Hhigh) Hwrite) as (Hstored & Hreflection).
  subst stored.
  change (scalar_exact_board_split_store_reflection 0x80000000 h body rom ram va w first
    (bv_to_little_endian (width_bytes_Z w) 8 (bv_unsigned data)) final) in Hreflection.
  rewrite Hbytes in Hreflection.
  exact (conj Houtcome Hreflection).
Qed.

Theorem scalar_exact_board_fp_split_active_store_reflects
    h s fetched rom ram step_no fmt rs src (imm : bv 12) raw reentrant first
    t_irq t_reenter t_fetch t_decode observed final trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let w := scalar_fp_access_width fmt in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let instruction := scalar_sail_fp_store fmt imm rs src in
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  sail_run handle (Sail.ext_decode raw) (fetched, mem) instruction (fetched, mem) t_decode ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  R_hart h body ->
  R_scalar_direct_translation_cache (hart_tlb h) body ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled body eff ->
  scalar_exact_board_sv39_controls 0x80000000 body ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  0 < first < width_bytes_Z w ->
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
    ST.returnM (first, width_bytes_Z w - first) ->
  translation_active cs eff = true ->
  scalar_exact_board_split_store_ram_base h ram va first (word_to_le_bytes w (read_freg h src)) ->
  sail_run handle (Sail.run_hart_active step_no) (s, mem) observed final trace ->
  (exists t_exec,
    sail_run handle (Sail.execute instruction)
      (body, mem) Sail.RETIRE_SUCCESS final t_exec /\
    observed = ST.Step_Execute
      (ST.Retire_Success tt, active_base_instruction_info s raw instruction reentrant) /\
    scalar_exact_board_split_store_reflection 0x80000000 h body rom ram va w first
      (word_to_le_bytes w (read_freg h src)) final) \/
  (exists error executed t_exec,
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (scalar_store_payload w (read_freg h src)) (ST.Store ST.Data) false false false)
      (body, mem) (Values.Err error) executed t_exec /\
    match error with
    | ST.ExecuteAs _ => True
    | _ => observed = ST.Step_Execute
          (error, active_base_instruction_info s raw instruction reentrant) /\ final = executed
    end).
Proof.
  intros board cfg handle bus w cs priv eff va mem body instruction Hirq Hreenter Hfetch Hdecode Help Hhart Hcache
    Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Hbounds Hsplit Htranslated Hroute Hrun.
  destruct (sail_run_hart_active_matched_base_execution_inversion board step_no s mem
    fetched mem fetched mem raw instruction reentrant t_irq t_reenter t_fetch t_decode observed final trace
    Hirq Hreenter Hfetch Hdecode Help Hrun) as (executed & outcome & t_exec & Hexec & Hexit).
  destruct (scalar_exact_board_fp_split_store_execute_reflects h body rom ram
    fmt rs src imm first outcome executed t_exec Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Hbounds Hsplit Htranslated Hroute Hexec)
    as [(Hsuccess & Hdata) | (error & t_virtual & Herror & Heq)].
  - left. subst outcome.
    change (observed = ST.Step_Execute
      (ST.Retire_Success tt, active_base_instruction_info s raw instruction reentrant) /\
      final = executed) in Hexit.
    destruct Hexit as (Hobserved & Hfinal). subst executed.
    exists t_exec. exact (conj Hexec (conj Hobserved Hdata)).
  - right. subst outcome. eauto.
Qed.
