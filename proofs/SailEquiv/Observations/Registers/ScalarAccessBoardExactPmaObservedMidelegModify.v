(** * Observed CSR set and clear at mideleg with exact retirement labels *)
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
  IrqEquivUpdateFull CsrComposition CsrEquiv_PlainRw CsrEquiv_TrapCsrs XRegBridge PCBridge WfiBoundary
  ScalarAccessCsrDecodeSymbolicComplete CsrEquiv_DecodeMscratch ScalarAccessCauseModify ScalarAccessCauseModifySource
  ScalarAccessSourceBoardMacro
  ScalarAccessCsrDecodeComplete ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardControls ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchFaultSchedule ICacheBoundary
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude ScalarAccessUpdateMip.
From RocqVMProofs.SailEquiv Require Import ScalarAccessReachableEpc PrivEquiv_MretSret ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require ActualResetRHart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessMidelegWrite.
From RocqVMProofs.SailEquiv Require Import ScalarAccessMidelegModify ScalarAccessBoardMidelegModify.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_reachable_observed_mideleg_modify_retires `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info operand rd (immediate clear : bool) :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let addr := trap_mideleg_addr in
  let op := scalar_cause_modify_op clear in
  let raw := encode_csr_raw addr operand rd immediate op in
  let sail_insn := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate op in
  let source_insn := scalar_mideleg_modify_source_insn operand rd immediate clear in
  let old := csr_mideleg (hart_csr h) in
  let value := if bool_decide (bv_unsigned operand = 0) then old else
    bv_and (scalar_mideleg_modify_value h operand immediate clear) (Z_to_bv 64 0x2222) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  ST.instr_info_instbits info = raw ->
  hart_priv h = PrivM ->
  scalar_mideleg_modify_guard h operand immediate clear ->
  exists fetch_txns tlb ic cs',
    let h_read := set_icache (set_tlb h tlb) ic in
    let writeback := write_xreg (set_csr h_read cs') rd (scalar_csrrw_mideleg_old h rd) in
    let retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys' := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys)) in
    scalar_mideleg_modify_csr h operand immediate clear = Some cs' /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired fetch_txns) retired (sys_ram sys) /\
    sail_pc final = bv_add_Z (hart_pc h) 4 /\
    sail_xread final rd = scalar_csrrw_mideleg_old h rd /\
    scalar_mideleg_lookup final = csr_mideleg cs' /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' retired final /\
    waiting = false /\ final_mem = board_memory sys' /\ scalar_board_controls_preserved s final /\
    scalar_mideleg_lookup final = value.
Proof.
  intros initial addr op raw sail_insn source_insn old value Hinvariant Hactual Hretired Htyped
    Hcompressed Hbits Hmachine Hguard.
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
  destruct (scalar_mideleg_modify_csr_available h operand immediate clear) as (cs' & Hwrite).
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  change (fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic)) in Hsource.
  assert (Hdecode : decode32 raw = Some source_insn).
  { unfold raw, source_insn, scalar_mideleg_modify_source_insn, op,
      scalar_cause_modify_op, scalar_cause_modify_source_op. destruct immediate, clear.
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
  destruct (scalar_sail_board_mideleg_modify_checked_fetch 0x80000000 sys h s step_no
    operand rd immediate clear tlb ic txns cs'
    Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware HS Hwait Hnone Hmachine Hguard Hwrite
    ltac:(intros Hsample Hsample_cache; split; [exact Hsource|]; split; [exact Hbus|];
      exists fetched, tf, []; exact (conj Hfetch (conj Hfetched_cache (conj Hframe Hdecode_regs))))
    Htrace Hcycle Hretire)
    as (paired & paired_trace & Hlabel & Hmacro & _ & Hround & Hhart_final & Hdevices_final &
      Hcache_final & Hmip_final & Hpc & Hlink & Hcsr & Hframe_final & Hwait_final &
      Hreserve_final & Hmhartid_final).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hmacro)
    as (Hwait_actual & Hend & Hmemory & _).
  subst paired.
  set (h' := set_sbuf (retire_to
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) cs')
      rd (scalar_csrrw_mideleg_old h rd)) (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  assert (Hclock : scalar_board_clocked_macro_execution board step_no sys h s sys' h' final).
  { now apply scalar_board_clocked_macro_from_controls. }
  destruct Hround as [Hsource_steps _ _].
  assert (Hvalue : scalar_mideleg_lookup final = value).
  { rewrite Hcsr. exact (scalar_mideleg_modify_selected _ _ _ _ _ Hwrite). }
  exists txns, tlb, ic, cs'.
  refine (conj Hwrite (conj Hlabel (conj Hpc (conj Hlink (conj Hcsr (conj Hclock
    (conj _ (conj Hwait_actual (conj Hmemory (conj Hframe_final Hvalue)))))))))).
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

Definition scalar_exact_board_observed_mideleg_modify_input i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  ST.register_lookup SailPostlude.sail_priv_reg s = ST.Machine /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info operand rd immediate clear,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      decode32 (ST.instr_info_instbits info) =
        Some (scalar_mideleg_modify_source_insn operand rd immediate clear) /\
      (bv_unsigned operand <> 0 ->
        bv_bit (scalar_mideleg_modify_sail_value s operand immediate clear) 13 = false).

Theorem scalar_exact_board_observed_mideleg_modify_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_mideleg_modify_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hmachine & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & operand & rd & immediate & clear & Htyped & Hcompressed & Hsource_decode & Hguard).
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
  assert (Hbits : ST.instr_info_instbits info = encode_csr_raw (trap_mideleg_addr)
    operand rd immediate (scalar_cause_modify_op clear)).
  { unfold scalar_mideleg_modify_source_insn, scalar_cause_modify_source_op in Hsource_decode.
    unfold scalar_cause_modify_op. destruct immediate, clear.
    - exact (scalar_decoded_csrimm_is_encoded _ (trap_mideleg_addr) operand rd ST.CSRRC Hsource_decode).
    - exact (scalar_decoded_csrimm_is_encoded _ (trap_mideleg_addr) operand rd ST.CSRRS Hsource_decode).
    - exact (scalar_decoded_csrreg_is_encoded _ (trap_mideleg_addr) operand rd ST.CSRRC Hsource_decode).
    - exact (scalar_decoded_csrreg_is_encoded _ (trap_mideleg_addr) operand rd ST.CSRRS Hsource_decode). }
  assert (Hguard_source : scalar_mideleg_modify_guard h operand immediate clear).
  { unfold scalar_mideleg_modify_guard.
    rewrite <- (scalar_mideleg_modify_sail_value_agrees h s operand immediate clear
      (scalar_exact_boundary_hart _ _ _ _ Hboundary)).
    exact Hguard. }
  destruct (scalar_exact_board_reachable_observed_mideleg_modify_retires
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info operand rd immediate clear
    Hinvariant Hrun Hretired ltac:(now rewrite Hactive) Hcompressed Hbits Hmachine_source Hguard_source)
    as (txns & tlb & ic & cs' & _ & Hsource & _ & _ & _ & Hclock & Hnext & _ & Hmem & Hcontrols & _).
  eexists _, _, (mkHartMacroObservation HRetired txns). split; [exact Hmem|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired). now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.
