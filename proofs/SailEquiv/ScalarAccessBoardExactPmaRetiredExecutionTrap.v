(** * Exclude a generated base instruction execution trap at typed retirement *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement ClockBridge IrqEquivUpdateFull
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PCBridge
  PrivEquiv_MretSretMacro ScalarAccessCounterGates ScalarAccessBoardExactPmaLoadBoardFinishLength
  ScalarAccessBoardCachePostlude ScalarAccessBoardControls ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredFetchWitness
  ScalarAccessActiveBaseInversion ScalarAccessActiveFetchInstructionBits SailIrqUpdate.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_typed_base_retirement_excludes_execution_trap `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info raw instruction :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  ST.instr_info_instbits info = raw ->
  Sail.ext_decode raw = ST.returnM instruction ->
  (forall tlb body, R_hart (set_tlb h tlb) body -> scalar_board_controls_preserved s body ->
    exists privilege context pc executed execution_trace,
      sail_run handle (Sail.execute instruction) (body, mem)
        (ST.Trap (privilege, context, pc)) executed execution_trace) ->
  False.
Proof.
  intros mem initial Hinvariant Hrun Hretired Htyped Hcompressed Hbits Hdecode Htrap.
  destruct (scalar_exact_board_reachable_observed_retirement_fetch_witness
    initial_ram disk sectors sys h s step_no waiting final final_mem trace Hinvariant Hrun Hretired)
    as (_ & observed_info & executed & t_irq & t_dispatch & t_active & txns & source &
      result & tlb & fetched & t_fetch & _ & _ & Hdispatch & Hactive & Hobserved & _ & Hmatch).
  pose proof (sail_macro_observation_unique handle step_no false (fun _ => true)
    initial s mem waiting final final_mem trace waiting final final_mem trace
    Hrun Hrun _ _ Htyped Hobserved) as Hsame.
  pose proof (f_equal smo_raw_step Hsame) as Hstep.
  change (ST.Step_Execute (ST.Retire_Success tt, info) =
    ST.Step_Execute (ST.Retire_Success tt, observed_info)) in Hstep.
  injection Hstep as Hinfo. subst observed_info.
  set (sampled := sample_retirement_state (sail_mip_before_callback s)) in *.
  pose proof Hmatch as (_ & _ & _ & Hfetch & Hfetched & _ & Hframe).
  pose proof (sail_scalar_run_hart_active_fetch_origin board step_no sampled mem fetched mem
    result t_dispatch t_fetch executed t_active (ST.Step_Execute (ST.Retire_Success tt, info))
    Hdispatch Hfetch Hactive Hcompressed) as Hresult.
  rewrite Hbits in Hresult. subst result.
  assert (Hreenter : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hdecode_run : sail_run handle (Sail.ext_decode raw)
    (fetched, mem) instruction (fetched, mem) []).
  { rewrite Hdecode. constructor. }
  destruct (sail_run_hart_active_matched_base_execution_inversion board step_no
    sampled mem fetched mem fetched mem raw instruction false t_dispatch [] t_fetch []
    (ST.Step_Execute (ST.Retire_Success tt, info)) executed t_active
    Hdispatch Hreenter Hfetch Hdecode_run (R_hart_no_landing_pad _ _ Hfetched) Hactive)
    as (active_end & execution & t_exec & Hexec & Hexit).
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  assert (Hbody : R_hart (set_tlb h tlb) body) by now apply R_hart_put_sail_nextpc.
  assert (Hbody_frame : scalar_fetch_data_reg_frame sampled body).
  { eapply scalar_fetch_data_reg_frame_trans with (s' := fetched).
    - intros r Htlb _. exact (Hframe r Htlb).
    - apply scalar_fetch_data_reg_frame_nextpc. }
  pose proof (scalar_board_controls_from_sampled_data_frame s body Hbody_frame) as Hbody_controls.
  destruct (Htrap tlb body Hbody Hbody_controls) as (privilege & context & pc & trapped & t_trap & Hfault).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexec Hfault) as (-> & _).
  destruct Hexit as [Hbad _]. discriminate Hbad.
Qed.
