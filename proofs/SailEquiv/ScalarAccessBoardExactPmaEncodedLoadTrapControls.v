(** * Recover full controls at the actual encoded LOAD trap boundary *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values MachineWord Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailRunDeterminism HartStateEquiv PCBridge ClockBridge
  SeqMacroOutcome IrqEquivUpdateFull MemComposition BoundaryOutcomeAgreement FenceEquiv
  ScalarAccessPointerMask ScalarAccessBoardControls ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ActiveOpImm ScalarAccessActiveBaseInversion ScalarAccessBoardExactPmaExecuteLoadInversion
  ScalarAccessBoardExactPmaLoadVirtualErrorTrap
  ScalarAccessMacroObservation
  ScalarAccessSampledActiveInversion ScalarAccessUpdateMip SailIrqUpdate SailPostlude
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile PrivEquiv_MretSretMacro
  ScalarAccessBoardExactPmaRetiredNoInterrupt IrqEquivTimerProfile IrqEquivUpdateFull.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardScalarSetup ScalarAccessBoardClockProfile
  ScalarAccessBoardExactPmaEncodedLoadTrapInversion ScalarAccessOrdinaryTrapHandler
  ScalarAccessOrdinaryTrapControlsFromActive.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_encoded_load_trap_controls_from_body `{FloatOps}
    sys h s step_no w (signed : bool) (imm : bv 12) rs rd
    tlb ic fetch_txns fetched t_fetch data_tlb body exc exception target reported
    t_virtual waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let raw := encode_load w signed imm rs rd in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let ctx := scalar_address_exception_context exception target in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  (w = W8 -> signed = true) ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  scalar_address_exception exc exception ->
  R_hart (set_tlb h data_tlb) body ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  ST.Trap (ST.register_lookup sail_priv_reg body, reported, sail_pc body) =
    Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body)) (ST.Virtaddr va) ->
  sail_run handle
    (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) false false false)
    (entry, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body, reported, sail_pc body)))
    (body, mem) t_virtual ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false code target) ->
  scalar_board_controls_preserved s final.
Proof.
  intros board handle mem cs priv eff raw va entry ctx code delegated vec Hboundary Hwait Hwidth
    Hfetch Hpaging Hsatp Hstatus Hpmm Hkind Hbody Hframe Hepc Hsd Hmachine Hvec Hoff
    Hvirtual Hactual Hobserve.
  destruct (scalar_exact_board_encoded_load_trap_has_virtual_error_and_active
    sys h s step_no w signed imm rs rd tlb ic fetch_txns fetched t_fetch waiting final final_mem trace
    code target Hboundary Hwait Hwidth Hfetch Hpaging Hsatp Hstatus Hpmm Hactual Hobserve)
    as (actual_priv & actual_report & actual_pc & executed & actual_virtual_trace &
      irq & info & irq_trace & active_trace & Hmatch & _ & Hirq & Hirq_active & Hactive).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hmatch Hvirtual)
    as (Hresult & Hend & _).
  assert (Herr : ST.Trap (actual_priv, actual_report, actual_pc) =
    ST.Trap (ST.register_lookup sail_priv_reg body, reported, sail_pc body)) by congruence.
  rewrite Herr, Hend in Hactive.
  pose proof Hfetch as (_ & _ & _ & _ & _ & _ & Hfetch_frame).
  pose proof (scalar_board_controls_through_translation s fetched body Hfetch_frame Hframe) as Hcontrols.
  pose proof (scalar_board_clock_filters_preserved s body Hcontrols
    (scalar_exact_boundary_clock _ _ _ _ Hboundary)) as Hclock.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
      (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) body))
      (MachineWord.N_to_word 1 1) = true).
    rewrite (scalar_board_data_register_frame s fetched body (ST.R_bitvector_64 ST.misa)
      Hfetch_frame Hframe) by (reflexivity || discriminate).
    change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
      (MachineWord.N_to_word 1 1) = true).
    rewrite (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary). reflexivity. }
  pose proof (scalar_ordinary_offset_trap_controls_from_active board step_no s irq body (set_tlb h data_tlb)
    mem exc exception target (ST.Virtaddr va) reported info irq_trace active_trace waiting final final_mem trace
    Hkind Hbody Hwait Hclock HS Hepc Hsd Hmachine Hvec Hirq Hirq_active Hoff Hactive Hactual) as Hpostlude.
  intros r Hin. exact (eq_trans (Hpostlude r Hin) (Hcontrols r Hin)).
Qed.
