(** * Exact board clocked retirement of PMP CSR instructions *)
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
  ScalarAccessPmpaddrWriteExact ScalarAccessBoardExactPmaFetchTotal.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.


Theorem scalar_exact_board_pmp_csr_from_matched_fetch `{FloatOps}
    sys h s step_no (rd : reg_id) (old : word64) raw (source_insn : Instr) sail_insn
    tlb' ic txns fetched tf cs' (update : ST.regstate -> ST.regstate) :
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
  let cs := hart_csr h in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_write := write_xreg (set_csr h_read cs') rd old in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  csr_mcountinhibit cs' = csr_mcountinhibit cs ->
  csr_mip_sw cs' = csr_mip_sw cs ->
  sstc_enabled cs' = sstc_enabled cs ->
  (forall r initial,
    ST.register_beq r scalar_sail_pmpaddr_reg = false ->
    ST.register_beq r (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) = false ->
    ST.register_lookup r (update initial) = ST.register_lookup r initial) ->
  (fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired) ->
  (forall initial,
    ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) initial =
      ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s ->
    R_hart h_read initial ->
    let body := sail_xwrite (update initial) rd old in
    (exists tr, sail_run handle (Sail.execute sail_insn)
      (initial, mem) Sail.RETIRE_SUCCESS (body, mem) tr) /\
    R_hart h_write body /\ sail_nextpc body = sail_nextpc initial) ->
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
  intros board cfg irqs mtime rom ram s_irq sampled handle mem bus
    cs h_read h_write retired h_final sys_final
    Hboundary Hwait Hnone Hcount Hsw Hstce Hupdate Hsource Hbody_run
    Hmatch Htrace_success Hdecode_regs.
  destruct Hmatch as (Hsource_fetch & Hbus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_value.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware
    Hwaiting Hreservation Hzero Hmisa Hmhartid].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa_value; reflexivity).
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { unfold s_irq. destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq (ST.register_lookup sail_priv_reg s_irq)
    Hzero_irq) as [Hcy Hir].
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).

  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  set (updated := update body).
  set (body_out := sail_xwrite updated rd old).
  set (final := tick_clock_state (successful_try_step_state body_out)).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched body tlb' ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & Hnext & Hbody_frame).
  change (R_hart h_read body) in Hbody.
  assert (Hcfg_body : ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) body =
      ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s).
  { unfold body, put_sail_nextpc.
    rewrite register_lookup_set_other, Hframe by (reflexivity || discriminate).
    unfold sampled. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (Hbody_run body Hcfg_body Hbody) as ((te & Hexec) & Hwrite & Hexec_next).
  change (sail_run handle (Sail.execute sail_insn)
    (body, mem) Sail.RETIRE_SUCCESS (body_out, mem) te) in Hexec.
  change (R_hart h_write body_out) in Hwrite.
  change (sail_nextpc body_out = sail_nextpc body) in Hexec_next.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem
    _ _ _ _ _ _ Hdecode_regs) as Hdecode.
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_base handle
    ltac:(intros T e [regs memory]; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity)
    sampled mem fetched mem fetched mem body_out mem step_no raw sail_insn
    false td [] tf [] te (outcome := Sail.RETIRE_SUCCESS)
    Hdispatch Hreenter Hfetch Hdecode Hlanding I Hexec) as (tb & Hactive_run).
  set (info := active_base_instruction_info sampled raw sail_insn false).
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg body_out = ST.HART_ACTIVE tt).
  { apply (R_hart_active h_write body_out Hwrite).
    unfold h_write, h_read, write_xreg, set_csr. destruct (bool_decide (bv_unsigned rd = 0)); exact Hwait. }
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hactive_irq.
  pose proof (R_hart_no_trigger_index h_write body_out Hwrite) as Htrigger.
  destruct (sail_scalar_macro_retired_from_active board step_no false s mem s_irq body_out mem
    info ti tb Hirq Hactive_irq Hactive_run Hactive_body Htrigger) as (trace & Hmacro).
  assert (Houtcome : sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired).
  { eapply sail_scalar_macro_observes_active; try eassumption.
    rewrite (R_hart_active h s Hrel Hwait). reflexivity. }

  destruct (scalar_counter_gates_after_fetch_data cs s_irq body
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcy Hir Hbody_frame) as [Hcycle_body Hretire_body].
  assert (Hcsr : hart_csr h_write = cs').
  { unfold h_write. rewrite MisaPreservation.write_xreg_preserves_csr. reflexivity. }
  assert (Hcycle : clock_gate body_out (ST.register_lookup sail_priv_reg body_out) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h_write)) 0)).
  { rewrite Hcsr, Hcount.
    unfold body_out, clock_gate. fold sail_mcountinhibit_reg.
    rewrite (sail_xwrite_lookup_other_number updated rd old ST.mcyclecfg) by
      (cbn [ST.num_of_register_bitvector_64]; lia).
    rewrite (sail_xwrite_lookup_other_bucket updated rd old sail_priv_reg) by
      (intros; discriminate).
    rewrite (sail_xwrite_lookup_other_bucket updated rd old sail_mcountinhibit_reg) by
      (intros; discriminate).
    unfold updated. rewrite !Hupdate by reflexivity.
    exact Hcycle_body. }
  assert (Hretire : ST.register_lookup sail_minstret_increment_reg body_out =
    negb (bv_bit (csr_mcountinhibit (hart_csr h_write)) 2)).
  { rewrite Hcsr, Hcount. unfold body_out, updated.
    rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate).
    rewrite Hupdate by reflexivity.
    exact Hretire_body. }
  pose proof (scalar_retire_to_hart_agrees h_write body_out Hwrite Hcycle Hretire Htrigger) as Hfinal.
  change (R_hart (retire_to h_write (sail_nextpc body_out)) final) in Hfinal.
  rewrite Hexec_next, Hnext in Hfinal.
  change (R_hart retired final) in Hfinal.
  pose proof (Hsource Hsource_fetch) as Hsource_step.
  assert (Hretired_empty : hart_sbuf retired = []).
  { exact (R_hart_sbuf_nil _ _ Hfinal). }
  assert (Hmain : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation HRetired txns) h_final ram).
  { replace txns with (txns ++ map drain_txn (hart_sbuf retired))
      by now rewrite Hretired_empty, app_nil_r.
    eapply LabeledMacro with (event := HBus txns) (h1 := retired) (b1 := ram).
    - exact Hbuffer.
    - apply LabeledBoundaryBus. exact Hsource_step.
    - exact Hbus.
    - rewrite Hretired_empty. constructor. }
  assert (Hrelated_final : R_hart h_final final).
  { unfold h_final. rewrite (set_sbuf_nil_of_empty _ Hretired_empty). exact Hfinal. }
  assert (Hrequests : scalar_ram_macro_requests board txns).
  { exact (scalar_successful_ram_transactions_routable board txns ram ram Htrace_success Hbus). }
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys_final).
  { eapply scalar_sail_board_source_macro_realizes_sys_steps with
      (observation := mkHartMacroObservation HRetired txns); try eassumption.
    exact (scalar_sail_board_ram_trace_routes 0x80000000). }
  assert (Hbody_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_beq r scalar_sail_pmpaddr_reg = false ->
    ST.register_beq r (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) = false ->
    ST.register_lookup r updated = ST.register_lookup r s).
  { intros r Htlb Hnextpc Hinc Hreg Hpmp Hcfg.
    unfold updated, body, put_sail_nextpc.
    rewrite Hupdate, register_lookup_set_other, Hframe by assumption.
    unfold sampled. rewrite sample_retirement_lookup_other by exact Hinc.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hdevices_final : R_sail_board_devices sys_final final).
  { apply (scalar_successful_postlude_ticks_board_devices sys).
    apply scalar_ram_load_wb_preserves_board_devices.
    destruct Hdev as [[Hmsip Hcmp Htime] Hsignals]. constructor.
    - constructor; rewrite Hbody_lookup by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !Hbody_lookup by (reflexivity || discriminate). }
  assert (Htlb_final : hart_tlb h_final = tlb').
  { unfold h_final, retired, h_write, h_read, retire_to, set_sbuf, set_pc, set_csr, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Htlb_final. apply scalar_ram_load_clock_preserves_direct_cache.
    apply (scalar_direct_cache_lookup_frame tlb' fetched); [|exact Hfetched_cache].
    unfold updated, body, put_sail_nextpc, sampled.
    now rewrite Hupdate, register_lookup_set_other by reflexivity. }
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin. unfold final, body_out.
    rewrite (scalar_board_controls_through_clock _ r Hin),
      (scalar_board_controls_through_xwrite _ _ _ r Hin).
    unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hbody_lookup; reflexivity || discriminate. }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr h_final) final).
  { unfold h_final, retired, h_write, retire_to. cbn [set_sbuf set_pc set_csr hart_csr].
    rewrite MisaPreservation.write_xreg_preserves_csr.
    eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
      [exact Hsw|exact Hstce| |].
    - unfold final, body_out, sail_mip_raw, r_mip, updated, body, put_sail_nextpc.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia).
      rewrite Hupdate, register_lookup_set_other, Hframe
        by (reflexivity || discriminate).
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final h_final final).
  { exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s
      h_final final ram trace Hschedule Hmacro eq_refl Hrelated_final Hdevices_final Hfinal_cache
      Hfinal_controls Hfinal_mip). }
  assert (Hclocked : scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final).
  { now apply scalar_board_clocked_macro_from_controls. }
  assert (Hkept : hart_wait h_final = hart_wait h /\ hart_reservation h_final = hart_reservation h).
  { change (hart_wait (write_xreg (set_csr (set_icache (set_tlb h tlb') ic) cs') rd old) = hart_wait h /\
      hart_reservation (write_xreg (set_csr (set_icache (set_tlb h tlb') ic) cs') rd old) = hart_reservation h).
    unfold write_xreg, set_csr, set_icache, set_tlb.
    destruct (bool_decide (bv_unsigned rd = 0)); split; reflexivity. }
  assert (Hreservation_final : R_sail_reservation (hart_reservation h_final) final).
  { unfold R_sail_reservation in *. rewrite (proj2 Hkept).
    unfold final, body_out.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite sail_xwrite_lookup_other by (intros; reflexivity).
    now rewrite Hbody_lookup by (reflexivity || discriminate). }
  assert (Hmhartid_final : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
  { unfold final, body_out.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia).
    now rewrite Hbody_lookup by (reflexivity || discriminate). }
  exists final, trace. split; [exact Hmain|]. split; [exact Hmacro|].
  split; [exact Houtcome|]. split; [exact Hclocked|].
  split; [|exact Hfinal_controls].
  constructor; try assumption.
  - intros hid Hhid.
    change (<[0%nat := h_final]> (sys_harts sys) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle.
  - change (<[0%nat := h_final]> (sys_harts sys) !! 0%nat = Some h_final). apply lookup_insert_eq.
  - exact (R_hart_sbuf_nil _ _ Hrelated_final).
  - eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hfinal_controls.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto.
  - apply R_wfi_boundary_active. now rewrite (proj1 Hkept).
  - exact (scalar_board_clock_filters_preserved s final Hfinal_controls Hzero).
  - exact (scalar_board_silent_schedule_preserves_misa board sys sys_final Hschedule Hmisa).
Qed.

