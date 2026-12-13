(** * CSRRW mscratch with typed retirement and an exact fetched source label *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv IrqEquivTimerProfile
  IrqEquivUpdateFull CsrComposition CsrEquiv_PlainRw XRegBridge PCBridge WfiBoundary
  ScalarAccessMscratchDecode ScalarAccessMscratchSourceStep ScalarAccessMscratchWriteback
  ScalarAccessSourceBoardMacro ScalarAccessBoardMscratch ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardControls ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchFaultSchedule ICacheBoundary
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch.
From RocqVMProofs.SailEquiv Require SailPostlude ScalarAccessUpdateMip.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_reachable_observed_mscratch_write_retires `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info rs1 rd :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let raw := encode_csr_reg plain_mscratch_addr rs1 rd ST.CSRRW in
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
    let writeback := write_xreg (set_csr h_read cs') rd (scalar_csrrw_mscratch_old h rd) in
    let retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys' := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys)) in
    csr_write (hart_csr h) PrivM plain_mscratch_addr (read_xreg h rs1) = Some cs' /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired fetch_txns) retired (sys_ram sys) /\
    sail_xread final rd = scalar_csrrw_mscratch_old h rd /\
    ST.register_lookup plain_mscratch_reg final = read_xreg h rs1 /\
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
  destruct (scalar_mscratch_write_available (hart_csr h) (read_xreg h rs1)) as (cs' & Hwrite).
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  change (fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic)) in Hsource.
  pose proof (proj1 (decode_mscratch_csr_reg_agrees_any rs1 rd ST.CSRRW)) as Hdecode.
  change (decode32 raw = Some (I_CSRReg CsrRW rd rs1 plain_mscratch_addr)) in Hdecode.
  rewrite Hdecode in Hsource.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 raw (Some (I_CSRReg CsrRW rd rs1 plain_mscratch_addr)) tlb ic
    (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus)) as Hicache.
  destruct (scalar_sail_board_csrrw_mscratch_checked_fetch 0x80000000 sys h s step_no
    rs1 rd tlb ic txns cs' Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware HS
    Hwait Hnone Hmachine Hwrite
    ltac:(intros Hsample Hsample_cache; split; [exact Hsource|]; split; [exact Hbus|];
      exists fetched, tf; exact (conj Hfetch (conj Hfetched_cache Hframe)))
    Htrace Hcycle Hretire)
    as (paired & paired_trace & Hlabel & Hmacro & _ & Hround & Hhart_final & Hdevices_final &
      Hcache_final & Hmip_final & Hmhartid_final & _ & Hlink & Hcsr & Hframe_final & Hwait_final & Hreserve_final).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hmacro)
    as (Hwait_actual & Hend & Hmemory & _).
  subst paired.
  set (h' := set_sbuf (retire_to
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) cs')
      rd (scalar_csrrw_mscratch_old h rd)) (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  assert (Hclock : scalar_board_clocked_macro_execution board step_no sys h s sys' h' final).
  { now apply scalar_board_clocked_macro_from_controls. }
  destruct Hround as [Hsource_steps _ _].
  exists txns, tlb, ic, cs'.
  refine (conj Hwrite (conj Hlabel (conj Hlink (conj Hcsr (conj Hclock
    (conj _ (conj Hwait_actual (conj Hmemory Hframe_final)))))))).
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
