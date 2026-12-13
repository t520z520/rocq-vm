(** * Exact board clocked retirement of pmpcfg0 and pmpcfg2 set/clear operations *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv XRegBridge IrqEquivActive
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge FenceEquiv
  SeqMacroOutcome SeqMacro BoundaryOutcomeAgreement RamChunks BareFetch StoreBuffer
  TryStepSuccess ScalarAccessLoadState ActiveOpImm
  ScalarAccessActiveLoad ScalarAccessRetiredMacro ScalarAccessRetiredState
  ScalarAccessMacroObservation ScalarAccessPmaRangeComposition
  IrqEquivTimerProfile IrqEquivSourceMipBridge SigEquiv ScalarAccessUpdateMip ScalarAccessSampledNoIrq
  IrqEquivUpdateFull SailIrqUpdate MacroSchedule SailBoardInputs
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls
  ScalarAccessBoardSoftwareMip ScalarAccessBoardCachePostlude ScalarAccessBoardPostlude
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessFetchDataFrame ScalarAccessCounterGates MisaPreservation PrivEquiv_MretSretMacro
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ScalarAccessBoardClockSchedule ScalarAccessBoardClockProfile
  ScalarAccessBoardClockMisaProfile ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslationReflect LrScEquiv WfiBoundary
  ScalarAccessPmpcfgCsrWrite ScalarAccessPmpcfgRegisterWrite ScalarAccessPmpcfgCsrRelation ScalarAccessPmpcfgWriteBody ScalarAccessPmpcfgModifyBody
  ScalarAccessMachineStatusWriteHart ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaPmpCsrRound ScalarAccessCauseModify.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.


Theorem scalar_exact_board_pmpcfg_modify_from_matched_fetch `{FloatOps}
    sys h s step_no (second : bool) (operand rd : reg_id) (immediate clear : bool) tlb' ic txns fetched tf cs' :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let raw := scalar_pmpcfg_modify_word second operand rd immediate clear in
  let source_insn := scalar_pmpcfg_modify_source_insn second operand rd immediate clear in
  let sail_insn := scalar_pmpcfg_modify_sail_insn second operand rd immediate clear in
  let cs := hart_csr h in
  let zero := bool_decide (bv_unsigned operand = 0) in
  let value := scalar_cause_modify_value
    (pack_pmpcfg_8 (csr_pmp cs) (scalar_pmpcfg_source_base second))
    (scalar_status_operand h immediate operand) clear in
  let old := scalar_pmpcfg_csrrw_old second h rd in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_write := write_xreg (set_csr h_read cs') rd old in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  hart_priv h = PrivM ->
  scalar_pmpcfg_modify_csr h second operand immediate clear = Some cs' ->
  scalar_exact_board_fetch_match h sampled rom ram txns
    (FetchOk 4 raw (Some source_insn) tlb' ic) (ST.F_Base raw) tlb' fetched tf ->
  Forall scalar_ram_load_store_success txns ->
  sail_run (with_registers reject_effects) (Sail.ext_decode raw) fetched sail_insn fetched [] ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram s_irq sampled handle mem bus raw source_insn sail_insn
    cs zero value old h_read h_write retired h_final sys_final
    Hboundary Hwait Hnone Hmachine Hwrite_csr Hmatch Htrace_success Hdecode_regs.
  destruct (scalar_pmpcfg_modify_csr_frame h second operand immediate clear _ Hwrite_csr) as (Hcount & Hsw & Hstce).
  eapply (scalar_exact_board_pmp_csr_from_matched_fetch
    sys h s step_no rd old raw source_insn sail_insn tlb' ic txns fetched tf cs'
    (fun initial => if zero then initial else scalar_pmpcfg_register_write_state second initial value));
    try eassumption.
  - intros r initial _ Hcfg.
    destruct zero; [reflexivity|].
    exact (scalar_pmpcfg_register_write_state_other second initial value r Hcfg).
  - intro Hsource_fetch.
    pose proof (scalar_pmpcfg_modify_source_retires cfg irqs mtime h txns raw tlb' ic
      second operand rd immediate clear cs' Hmachine Hwait Hnone Hwrite_csr Hsource_fetch) as Hstep.
    change (hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
      (retire_csr_to cs (scalar_pmpcfg_csr_addr second) (negb zero)
        h_write (bv_add_Z (hart_pc h) 4))) in Hstep.
    assert (Hcsr : hart_csr h_write = cs').
    { unfold h_write. rewrite MisaPreservation.write_xreg_preserves_csr. reflexivity. }
    assert (Hretire : retire_csr_to cs (scalar_pmpcfg_csr_addr second) (negb zero)
      h_write (bv_add_Z (hart_pc h) 4) = retired).
    { unfold retired, retire_csr_to, retire_to, bump_counters.
      rewrite Hcsr, Hcount. destruct zero, second; reflexivity. }
    now rewrite Hretire in Hstep.
  - intros initial _ Hrelated.
    exact (scalar_sail_pmpcfg_modify_hart_body board mem h_read initial
      second operand rd immediate clear cs' Hrelated Hmachine Hwrite_csr).
Qed.
