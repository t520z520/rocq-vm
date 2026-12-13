(** * Observed nonzero-source CSR set and clear retirement at mcause and scause *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome MacroSchedule
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv IrqEquivTimerProfile
  IrqEquivUpdateFull CsrComposition CsrEquiv_PlainRw XRegBridge PCBridge WfiBoundary
  ScalarAccessCauseWrite CsrEquiv_DecodeMscratch
  ScalarAccessSourceBoardMacro
  ScalarAccessCsrDecodeComplete ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardControls ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchFaultSchedule ICacheBoundary
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude ScalarAccessUpdateMip.
From RocqVMProofs.SailEquiv Require Import ScalarAccessCsrDecodeSymbolicComplete.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardCauseWrite ScalarAccessCauseModify
  ScalarAccessCauseModifySource ScalarAccessCauseModifyDecode.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_reachable_observed_cause_nonzero_modify_arbitrary_rd_retires `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info operand rd (supervisor immediate clear : bool) :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let addr := scalar_cause_addr supervisor in
  let op := scalar_cause_modify_op clear in
  let raw := encode_csr_raw addr operand rd immediate op in
  let sail_insn := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate op in
  let source_insn := scalar_cause_modify_source_insn supervisor operand rd immediate clear in
  let value := scalar_cause_modify_value (scalar_cause_get (hart_csr h) supervisor)
    (scalar_cause_modify_operand h immediate operand) clear in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  ST.instr_info_instbits info = raw ->
  hart_priv h = PrivM ->
  bv_unsigned operand <> 0 ->
  exists fetch_txns tlb ic cs',
    let h_read := set_icache (set_tlb h tlb) ic in
    let writeback := write_xreg (set_csr h_read cs') rd (scalar_csrrw_cause_old h supervisor rd) in
    let retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys' := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys)) in
    csr_write (hart_csr h) PrivM addr value = Some cs' /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired fetch_txns) retired (sys_ram sys) /\
    sail_pc final = bv_add_Z (hart_pc h) 4 /\
    sail_xread final rd = scalar_csrrw_cause_old h supervisor rd /\
    scalar_cause_lookup final supervisor = scalar_cause_get cs' supervisor /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' retired final /\
    waiting = false /\ final_mem = board_memory sys' /\ scalar_board_controls_preserved s final /\
    scalar_cause_lookup final supervisor =
      legalize_cause_rva20s64 (scalar_cause_get (hart_csr h) supervisor) value supervisor.
Proof.
  intros initial addr op raw sail_insn source_insn value Hinvariant Hactual Hretired Htyped
    Hcompressed Hbits Hmachine Hnonzero.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info raw
    Hinvariant Hactual Hretired Htyped Hcompressed Hbits)
    as (Hwait & txns & tlb & ic & fetched & tf & Hmatch & Htrace).
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final
    final_mem trace Hboundary Hwait Hactual Hretired) as Hnone.
  pose proof (scalar_exact_board_boundary_misa _ _ _ _ Hboundary) as Hmisa_value.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa_value; reflexivity).
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware
    Hwaiting Hreservation Hzero Hmisa Hmhartid].
  set (irq := sail_mip_before_callback s).
  assert (Hzero_irq : scalar_board_clock_filters_clear irq).
  { unfold irq. destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear _ (ST.register_lookup sail_priv_reg irq) Hzero_irq)
    as [Hcycle Hretire].
  assert (Hcause_write : exists cs',
    csr_write (hart_csr h) PrivM addr value = Some cs').
  { destruct supervisor; eexists; reflexivity. }
  destruct Hcause_write as (cs' & Hwrite).
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  change (fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic)) in Hsource.
  assert (Hdecode : decode32 raw = Some source_insn).
  { unfold raw, source_insn, op, scalar_cause_modify_op, scalar_cause_modify_source_insn,
      scalar_cause_modify_source_op. destruct immediate, clear.
    - apply (vm_decode_csr_imm addr operand rd ST.CSRRC).
    - apply (vm_decode_csr_imm addr operand rd ST.CSRRS).
    - apply (vm_decode_csr_reg addr operand rd ST.CSRRC).
    - apply (vm_decode_csr_reg addr operand rd ST.CSRRS). }
  rewrite Hdecode in Hsource.
  pose proof (scalar_sail_decode_csr_symbolic addr operand rd immediate op) as Hdecode_sail.
  change (Sail.ext_decode raw = ST.returnM sail_insn) in Hdecode_sail.
  assert (Hdecode_regs : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
    fetched sail_insn fetched []).
  { rewrite Hdecode_sail. constructor. }
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 raw (Some source_insn) tlb ic (sys_ram sys) ltac:(lia)
    Hcoherent Hsource Hbus)) as Hicache.
  destruct (scalar_sail_board_cause_update_checked_fetch 0x80000000 sys h s step_no
    rd supervisor tlb ic txns cs' raw sail_insn source_insn value
    Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware HS Hwait Hnone Hmachine Hwrite
    ltac:(intros Hsample Hsample_cache; split; [exact Hsource|]; split; [exact Hbus|];
      exists fetched, tf, []; exact (conj Hfetch (conj Hfetched_cache (conj Hframe Hdecode_regs))))
    ltac:(intros body_initial Hinitial HSbody;
      exact (scalar_cause_modify_masked_body board (board_memory sys) (set_icache (set_tlb h tlb) ic)
        body_initial supervisor operand rd immediate clear cs' Hnonzero Hinitial Hmachine HSbody Hwrite))
    (scalar_cause_modify_source_retires cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      h txns raw tlb ic supervisor operand rd immediate clear cs' Hnonzero Hmachine Hwait Hnone Hwrite)
    Htrace Hcycle Hretire)
    as (paired & paired_trace & Hlabel & Hmacro & _ & Hround & Hhart_final & Hdevices_final &
      Hcache_final & Hmip_final & Hpc & Hlink & Hcsr & Hframe_final & Hwait_final &
      Hreserve_final & Hmhartid_final).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hmacro)
    as (Hwait_actual & Hend & Hmemory & _).
  subst paired.
  set (h' := set_sbuf (retire_to
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) cs')
      rd (scalar_csrrw_cause_old h supervisor rd)) (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  assert (Hclock : scalar_board_clocked_macro_execution board step_no sys h s sys' h' final).
  { now apply scalar_board_clocked_macro_from_controls. }
  destruct Hround as [Hsource_steps _ _].
  assert (Hlegalized : scalar_cause_lookup final supervisor =
    legalize_cause_rva20s64 (scalar_cause_get (hart_csr h) supervisor) value supervisor).
  { rewrite Hcsr. exact (scalar_source_cause_write_value _ _ _ _ Hwrite). }
  exists txns, tlb, ic, cs'.
  refine (conj Hwrite (conj Hlabel (conj Hpc (conj Hlink (conj Hcsr (conj Hclock
    (conj _ (conj Hwait_actual (conj Hmemory (conj Hframe_final Hlegalized)))))))))).
  split.
  - eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  - split.
    + change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
      unfold h', retire_to, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache.
    + constructor; try assumption.
      * intros hid Hhid.
        change (<[0%nat := h']> (sys_harts sys) !! hid = None).
        rewrite lookup_insert_ne by congruence. now apply Hsingle.
      * change (<[0%nat := h']> (sys_harts sys) !! 0%nat = Some h'). apply lookup_insert_eq.
      * exact (R_hart_sbuf_nil _ _ Hhart_final).
      * eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
        intros r Hin. apply Hframe_final.
        unfold scalar_exact_board_sv39_control_registers in Hin.
        unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto.
      * exact (Hreserve_final Hreservation).
      * exact (scalar_board_clock_filters_preserved s final Hframe_final Hzero).
      * exact (scalar_board_silent_schedule_preserves_misa board sys sys' Hsource_steps Hmisa).
      * exact (eq_trans Hmhartid_final Hmhartid).
Qed.

Theorem scalar_exact_board_reachable_observed_cause_nonzero_modify_retires `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info operand rd (supervisor immediate clear : bool) :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let addr := scalar_cause_addr supervisor in
  let op := scalar_cause_modify_op clear in
  let raw := encode_csr_raw addr operand rd immediate op in
  let sail_insn := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate op in
  let source_insn := scalar_cause_modify_source_insn supervisor operand rd immediate clear in
  let value := scalar_cause_modify_value (scalar_cause_get (hart_csr h) supervisor)
    (scalar_cause_modify_operand h immediate operand) clear in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  ST.instr_info_instbits info = raw ->
  hart_priv h = PrivM ->
  (rd = Z_to_bv 5 0 \/ rd = Z_to_bv 5 1) -> bv_unsigned operand <> 0 ->
  exists fetch_txns tlb ic cs',
    let h_read := set_icache (set_tlb h tlb) ic in
    let writeback := write_xreg (set_csr h_read cs') rd (scalar_csrrw_cause_old h supervisor rd) in
    let retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys' := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys)) in
    csr_write (hart_csr h) PrivM addr value = Some cs' /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired fetch_txns) retired (sys_ram sys) /\
    sail_pc final = bv_add_Z (hart_pc h) 4 /\
    sail_xread final rd = scalar_csrrw_cause_old h supervisor rd /\
    scalar_cause_lookup final supervisor = scalar_cause_get cs' supervisor /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' retired final /\
    waiting = false /\ final_mem = board_memory sys' /\ scalar_board_controls_preserved s final /\
    scalar_cause_lookup final supervisor =
      legalize_cause_rva20s64 (scalar_cause_get (hart_csr h) supervisor) value supervisor.
Proof.
  intros initial addr op raw sail_insn source_insn value Hinvariant Hactual Hretired Htyped
    Hcompressed Hbits Hmachine Hrd Hnonzero.
  exact (scalar_exact_board_reachable_observed_cause_nonzero_modify_arbitrary_rd_retires
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info operand rd supervisor immediate clear
    Hinvariant Hactual Hretired Htyped Hcompressed Hbits Hmachine Hnonzero).
Qed.

Definition scalar_exact_board_observed_cause_nonzero_modify_input i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  ST.register_lookup SailPostlude.sail_priv_reg s = ST.Machine /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info operand rd supervisor immediate clear,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      (rd = Z_to_bv 5 0 \/ rd = Z_to_bv 5 1) /\ bv_unsigned operand <> 0 /\
      decode32 (ST.instr_info_instbits info) =
        Some (scalar_cause_modify_source_insn supervisor operand rd immediate clear).

Definition scalar_exact_board_observed_cause_nonzero_modify_arbitrary_rd_input i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  ST.register_lookup SailPostlude.sail_priv_reg s = ST.Machine /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info operand rd supervisor immediate clear,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      bv_unsigned operand <> 0 /\
      decode32 (ST.instr_info_instbits info) =
        Some (scalar_cause_modify_source_insn supervisor operand rd immediate clear).

Theorem scalar_exact_board_observed_cause_nonzero_modify_arbitrary_rd_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_cause_nonzero_modify_arbitrary_rd_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hmachine & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & operand & rd & supervisor & immediate & clear & Htyped & Hcompressed & Hnonzero & Hsource_decode).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  assert (Hretired : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome.
    change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
    rewrite Hactive.
    exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))).
    exact (conj Htyped eq_refl). }
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (R_hart_privilege _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hpriv.
  assert (Hmachine_source : hart_priv h = PrivM).
  { unfold R_privilege in Hpriv. rewrite Hmachine in Hpriv.
    destruct (hart_priv h); discriminate || reflexivity. }
  assert (Hbits : ST.instr_info_instbits info = encode_csr_raw (scalar_cause_addr supervisor)
    operand rd immediate (scalar_cause_modify_op clear)).
  { unfold scalar_cause_modify_source_insn, scalar_cause_modify_source_op in Hsource_decode.
    unfold scalar_cause_modify_op. destruct immediate, clear.
    - exact (scalar_decoded_csrimm_is_encoded _ (scalar_cause_addr supervisor) operand rd ST.CSRRC Hsource_decode).
    - exact (scalar_decoded_csrimm_is_encoded _ (scalar_cause_addr supervisor) operand rd ST.CSRRS Hsource_decode).
    - exact (scalar_decoded_csrreg_is_encoded _ (scalar_cause_addr supervisor) operand rd ST.CSRRC Hsource_decode).
    - exact (scalar_decoded_csrreg_is_encoded _ (scalar_cause_addr supervisor) operand rd ST.CSRRS Hsource_decode). }
  destruct (scalar_exact_board_reachable_observed_cause_nonzero_modify_arbitrary_rd_retires
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info operand rd supervisor immediate clear
    Hinvariant Hrun Hretired ltac:(now rewrite Hactive) Hcompressed Hbits Hmachine_source Hnonzero)
    as (txns & tlb & ic & cs' & _ & Hsource & _ & _ & _ & Hclock & Hnext & _ & Hmem & Hcontrols & _).
  eexists _, _, (mkHartMacroObservation HRetired txns). split; [exact Hmem|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired). now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.

Theorem scalar_exact_board_observed_cause_nonzero_modify_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_cause_nonzero_modify_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hmachine & Hadmit) Hrun.
  refine (scalar_exact_board_observed_cause_nonzero_modify_arbitrary_rd_ram_outcome_matcher
    initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm _ Hrun).
  split; [exact Hexit|]. split; [exact Htick|]. split; [exact Hmachine|].
  intros next_waiting next_final next_mem next_trace Hnext.
  destruct (Hadmit next_waiting next_final next_mem next_trace Hnext)
    as (info & operand & rd & supervisor & immediate & clear & Htyped & Hcompressed & _ & Hnonzero & Hdecoded).
  exists info, operand, rd, supervisor, immediate, clear.
  exact (conj Htyped (conj Hcompressed (conj Hnonzero Hdecoded))).
Qed.
