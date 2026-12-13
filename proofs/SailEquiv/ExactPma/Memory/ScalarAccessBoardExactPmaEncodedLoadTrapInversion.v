(** * Invert an actual encoded LOAD trap before classifying its physical route *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailRunDeterminism HartStateEquiv PCBridge ClockBridge
  SeqMacroOutcome IrqEquivUpdateFull MemComposition BoundaryOutcomeAgreement
  ScalarAccessPointerMask ScalarAccessBoardControls ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ActiveOpImm ScalarAccessActiveBaseInversion ScalarAccessBoardExactPmaExecuteLoadInversion
  ScalarAccessBoardExactPmaLoadVirtualErrorTrap
  ScalarAccessMacroObservation
  ScalarAccessSampledActiveInversion ScalarAccessUpdateMip SailIrqUpdate SailPostlude
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile PrivEquiv_MretSretMacro
  ScalarAccessBoardExactPmaRetiredNoInterrupt IrqEquivTimerProfile IrqEquivUpdateFull.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_encoded_load_trap_has_virtual_error_and_active `{FloatOps}
    sys h s step_no w (signed : bool) (imm : bv 12) rs rd
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace cause trap_address :
  let board := sail_rva20s64_board_config 0x80000000 in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let raw := encode_load w signed imm rs rd in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  (w = W8 -> signed = true) ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  exists fault_priv context fault_pc executed t_virtual irq info t_update t_active,
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (entry, mem) (Values.Err (ST.Trap (fault_priv, context, fault_pc))) executed t_virtual /\
    sail_exception_outcome context = HTrap false cause trap_address /\
    sail_run handle (Sail.update_mip tt) (s, mem) tt (irq, mem) t_update /\
    ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt /\
    sail_run handle (Sail.run_hart_active step_no)
      (sample_retirement_state irq, mem)
      (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))
      executed t_active.
Proof.
  intros board rom ram handle mem cs priv eff raw entry
    Hboundary Hwait Hwidth Hfetch Hpaging Hsatp Hstatus Hpmm Hrun Htrap.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no waiting final
    final_mem trace cause trap_address Hboundary Hwait Hrun Htrap) as Hnone.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @Operators_mwords.eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
      (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa; reflexivity).
  set (irq := sail_mip_before_callback s).
  set (sampled := sample_retirement_state irq).
  destruct (sail_scalar_update_mip_and_sampled_dispatch_none 0x80000000 sys step_no false
    h s mem Hhart HS (scalar_exact_boundary_devices _ _ _ _ Hboundary)
    (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) Hnone)
    as (t_update & t_dispatch & Hupdate & Hdispatch & Hsampled).
  pose proof (R_hart_active h sampled Hsampled Hwait) as Hactive.
  assert (Hirq_active : ST.register_lookup sail_hart_state_reg irq = ST.HART_ACTIVE tt).
  { unfold sampled in Hactive. now rewrite sample_retirement_lookup_other in Hactive by reflexivity. }
  destruct (sail_macro_sampled_active_inversion board step_no false (fun _ => true)
    s mem irq waiting final final_mem trace t_update Hupdate Hactive Hrun)
    as (observed & (active_regs, active_mem) & t_active & Hactive_run).
  assert (Hobserve : forall outcome,
    sail_architectural_outcome (ST.register_lookup sail_hart_state_reg s) observed = Some outcome ->
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace outcome).
  { intros outcome Hstatus_out.
    exact (sail_scalar_macro_observes_active board step_no false (fun _ => true)
      s mem irq mem active_regs active_mem final final_mem observed waiting t_update t_active trace
      outcome Hupdate Hirq_active Hactive_run Hrun Hstatus_out). }
  pose proof Hfetch as (_ & _ & _ & Hactual_fetch & Hfetched & _ & Hfetch_frame).
  assert (Hentry : R_hart (set_tlb h tlb1) entry) by (apply R_hart_put_sail_nextpc; exact Hfetched).
  pose proof (scalar_board_controls_through_translation s fetched entry Hfetch_frame
    ltac:(reflexivity)) as Hentry_frame.
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_frame Hpmm) as Hentry_pmm.
  assert (Hreentrant : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  set (instr := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, negb signed, width_bytes_Z w)).
  assert (Hdecode : sail_run handle (Sail.ext_decode raw) (fetched, mem) instr (fetched, mem) []).
  { unfold raw, instr. rewrite (sail_decode_load w signed imm rs rd Hwidth). constructor. }
  destruct (sail_run_hart_active_matched_base_execution_inversion board step_no sampled mem
    fetched mem fetched mem raw instr false t_dispatch [] t_fetch [] observed (active_regs, active_mem)
    t_active Hdispatch Hreentrant Hactual_fetch Hdecode (R_hart_no_landing_pad _ _ Hfetched) Hactive_run)
    as (executed & result & t_exec & Hexecute & Hstep).
  change (sail_run handle (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) (negb signed)
    (width_bytes_Z w)) (entry, mem) result executed t_exec) in Hexecute.
  destruct (sail_exact_board_execute_load_inversion 0x80000000 (set_tlb h tlb1) entry mem
    w rs rd imm (negb signed) result executed t_exec Hentry Hpaging Hsatp Hstatus Hentry_pmm Hexecute)
    as [(payload & read_regs & read_mem & t_vmem & t_info & t_addr & t_read & t_write & t_paging
      & _ & _ & _ & _ & _ & _ & _ & Hresult & _)
      | (error & Hvirtual & Hresult)].
  - subst result. cbn [Sail.RETIRE_SUCCESS] in Hstep.
    destruct Hstep as (Hstep & _).
    assert (Hretired : sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired).
    { apply Hobserve. rewrite Hstep, (R_hart_active h s Hhart Hwait). reflexivity. }
    pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hretired Htrap)
      as Himpossible.
    discriminate Himpossible.
  - subst result.
    destruct (scalar_exact_board_load_virtual_error_is_trap (set_tlb h tlb1) entry rom ram
      rs imm w error executed t_exec Hentry Hpaging Hsatp Hstatus Hentry_pmm Hvirtual)
      as (fault_priv & context & fault_pc & Herror).
    subst error. cbn beta iota zeta in Hstep.
    destruct Hstep as (Hstep & Hexecuted).
    assert (Hobserved_trap : sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
        (sail_exception_outcome context)).
    { apply Hobserve. rewrite Hstep. reflexivity. }
    set (info := active_base_instruction_info sampled raw instr false).
    exists fault_priv, context, fault_pc, executed, t_exec, irq, info, t_update, t_active.
    split; [exact Hvirtual|]. split.
    { exact (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hobserved_trap Htrap). }
    split; [exact Hupdate|]. split; [exact Hirq_active|].
    rewrite Hstep, Hexecuted in Hactive_run. exact Hactive_run.
Qed.

Theorem scalar_exact_board_encoded_load_trap_has_virtual_error `{FloatOps}
    sys h s step_no w (signed : bool) (imm : bv 12) rs rd
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace cause trap_address :
  let board := sail_rva20s64_board_config 0x80000000 in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let raw := encode_load w signed imm rs rd in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  (w = W8 -> signed = true) ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  exists fault_priv context fault_pc executed t_virtual,
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (entry, mem) (Values.Err (ST.Trap (fault_priv, context, fault_pc))) executed t_virtual /\
    sail_exception_outcome context = HTrap false cause trap_address.
Proof.
  intros board rom ram handle mem cs priv eff raw entry
    Hboundary Hwait Hwidth Hfetch Hpaging Hsatp Hstatus Hpmm Hrun Htrap.
  destruct (scalar_exact_board_encoded_load_trap_has_virtual_error_and_active
    sys h s step_no w signed imm rs rd tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace cause trap_address Hboundary Hwait Hwidth Hfetch
    Hpaging Hsatp Hstatus Hpmm Hrun Htrap)
    as (fault_priv & context & fault_pc & executed & t_virtual & _ & _ & _ & _ & Hvirtual & Hlabel & _).
  exists fault_priv, context, fault_pc, executed, t_virtual.
  exact (conj Hvirtual Hlabel).
Qed.
