(** * CSRRS and CSRRC mscratch with typed retirement and an exact fetched source label *)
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
  ScalarAccessMscratchDecode ScalarAccessMscratchSourceStep ScalarAccessMscratchWriteback
  ScalarAccessSourceBoardMacro ScalarAccessBoardMscratchModify ScalarAccessMscratchModify
  ScalarAccessCsrDecodeComplete ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardControls ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchFaultSchedule ICacheBoundary
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude ScalarAccessUpdateMip.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_reachable_observed_mscratch_modify_retires `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info rs1 rd (clear : bool) :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let raw := encode_csr_reg plain_mscratch_addr rs1 rd (scalar_mscratch_modify_sail_op clear) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  ST.instr_info_instbits info = raw ->
  hart_priv h = PrivM ->
  exists fetch_txns tlb ic cs',
    let h_read := set_icache (set_tlb h tlb) ic in
    let writeback := write_xreg (set_csr h_read cs') rd (csr_mscratch (hart_csr h)) in
    let retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys' := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys)) in
    scalar_mscratch_modify_csr h rs1 clear = Some cs' /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired fetch_txns) retired (sys_ram sys) /\
    sail_pc final = bv_add_Z (hart_pc h) 4 /\
    sail_xread final rd = (if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0 else csr_mscratch (hart_csr h)) /\
    ST.register_lookup plain_mscratch_reg final = csr_mscratch cs' /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' retired final /\
    waiting = false /\ final_mem = board_memory sys' /\ scalar_board_controls_preserved s final.
Proof.
  intros initial raw Hinvariant Hactual Hretired Htyped Hcompressed Hbits Hmachine.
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
  destruct (scalar_mscratch_modify_csr_available h rs1 clear) as (cs' & Hwrite).
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  change (fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic)) in Hsource.
  assert (Hop : vm_csrop (scalar_mscratch_modify_sail_op clear) = scalar_mscratch_modify_source_op clear)
    by (destruct clear; reflexivity).
  destruct (decode_mscratch_csr_reg_agrees_any rs1 rd (scalar_mscratch_modify_sail_op clear))
    as (Hdecode & Hdecode_sail).
  change (decode32 raw = Some (I_CSRReg (vm_csrop (scalar_mscratch_modify_sail_op clear))
    rd rs1 plain_mscratch_addr)) in Hdecode.
  rewrite Hop in Hdecode. rewrite Hdecode in Hsource.
  change (Sail.ext_decode raw = ST.returnM (ST.CSRReg (plain_mscratch_addr,
    ST.Regidx rs1, ST.Regidx rd, scalar_mscratch_modify_sail_op clear))) in Hdecode_sail.
  assert (Hdecode_regs : sail_run (with_registers reject_effects) (Sail.ext_decode raw) fetched
    (ST.CSRReg (plain_mscratch_addr, ST.Regidx rs1, ST.Regidx rd, scalar_mscratch_modify_sail_op clear))
    fetched []).
  { rewrite Hdecode_sail. constructor. }
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 raw (Some (I_CSRReg (scalar_mscratch_modify_source_op clear) rd rs1 plain_mscratch_addr))
    tlb ic (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus)) as Hicache.
  destruct (scalar_sail_board_mscratch_modify_checked_fetch 0x80000000 sys h s step_no
    rs1 rd clear tlb ic txns cs' Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware HS
    Hwait Hnone Hmachine Hwrite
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
      rd (csr_mscratch (hart_csr h))) (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  assert (Hclock : scalar_board_clocked_macro_execution board step_no sys h s sys' h' final).
  { now apply scalar_board_clocked_macro_from_controls. }
  destruct Hround as [Hsource_steps _ _].
  exists txns, tlb, ic, cs'.
  refine (conj Hwrite (conj Hlabel (conj Hpc (conj Hlink (conj Hcsr (conj Hclock
    (conj _ (conj Hwait_actual (conj Hmemory Hframe_final))))))))).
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

Definition scalar_exact_board_observed_mscratch_modify_input i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  ST.register_lookup SailPostlude.sail_priv_reg s = ST.Machine /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info rs1 rd clear,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      decode32 (ST.instr_info_instbits info) =
        Some (I_CSRReg (scalar_mscratch_modify_source_op clear) rd rs1 plain_mscratch_addr).

Theorem scalar_exact_board_observed_mscratch_modify_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_mscratch_modify_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hmachine & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & rs1 & rd & clear & Htyped & Hcompressed & Hsource_decode).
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
  assert (Hbits : ST.instr_info_instbits info = encode_csr_reg plain_mscratch_addr rs1 rd
    (scalar_mscratch_modify_sail_op clear)).
  { apply scalar_decoded_csrreg_is_encoded. destruct clear; exact Hsource_decode. }
  destruct (scalar_exact_board_reachable_observed_mscratch_modify_retires
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info rs1 rd clear
    Hinvariant Hrun Hretired ltac:(now rewrite Hactive) Hcompressed Hbits Hmachine_source)
    as (txns & tlb & ic & cs' & _ & Hsource & _ & _ & _ & Hclock & Hnext & _ & Hmem & Hcontrols).
  eexists _, _, (mkHartMacroObservation HRetired txns). split; [exact Hmem|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired). now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.
