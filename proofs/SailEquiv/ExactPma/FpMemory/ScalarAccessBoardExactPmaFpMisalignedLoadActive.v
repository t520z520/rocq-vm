(** * Reflect an active floating-point load through one misaligned fragment *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv PmpEquiv ScalarAccessDirectTranslationCache
  ScalarMstatusModePreservation ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaSplitLoadExecutionReflect ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaFpMisalignedLoadBody ScalarAccessActiveBaseInversion ActiveOpImm PCBridge ClockBridge.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_fp_misaligned_active_load_reflects
    h s fetched rom ram step_no fmt rs rd (imm : bv 12) raw reentrant
    t_irq t_reenter t_fetch t_decode observed final trace :
  let w := scalar_fp_access_width fmt in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let instruction := scalar_sail_fp_load fmt imm rs rd in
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
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  (forall walk pa tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle (Sail.run_hart_active step_no) (s, mem) observed final trace ->
  (exists t_exec,
    sail_run handle (Sail.execute instruction)
      (body, mem) Sail.RETIRE_SUCCESS final t_exec /\
    observed = ST.Step_Execute
      (ST.Retire_Success tt, active_base_instruction_info s raw instruction reentrant) /\
    scalar_exact_board_fp_reflected_misaligned_load h body rom ram fmt rs rd imm final) \/
  (exists error executed t_exec,
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (body, mem) (Err error) executed t_exec /\
    match error with
    | ST.ExecuteAs _ => True
    | _ => observed = ST.Step_Execute
          (error, active_base_instruction_info s raw instruction reentrant) /\ final = executed
    end).
Proof.
  intros w cs priv eff va mem body instruction Hirq Hreenter Hfetch Hdecode Help Hhart Hcache
    Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Hmisaligned Hranges Hroute Hrun.
  destruct (sail_run_hart_active_matched_base_execution_inversion board step_no s mem
    fetched mem fetched mem raw instruction reentrant t_irq t_reenter t_fetch t_decode observed final trace
    Hirq Hreenter Hfetch Hdecode Help Hrun) as (executed & outcome & t_exec & Hexec & Hexit).
  destruct (scalar_exact_board_fp_misaligned_execute_load_reflects h body rom ram
    fmt rs rd imm outcome executed t_exec Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Hmisaligned Hranges Hroute Hexec)
    as [(Hsuccess & Hdata) | (error & Heq & Herror)].
  - left. subst outcome.
    change (observed = ST.Step_Execute
      (ST.Retire_Success tt, active_base_instruction_info s raw instruction reentrant) /\
      final = executed) in Hexit.
    destruct Hexit as (Hobserved & Hfinal). subst executed.
    exists t_exec. exact (conj Hexec (conj Hobserved Hdata)).
  - right. subst outcome. eauto.
Qed.
