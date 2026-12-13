(** * Macro-frame retirement for RV64 compressed jump C.J *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus SailIrqUpdate ClockBridge PCBridge
  XRegBridge SeqMacroOutcome BoundaryOutcomeAgreement BareFetch StoreBuffer JumpAlignment LrScEquiv FenceEquiv
  TryStepSuccess IrqEquivActive
  IrqEquivTimerProfile IrqEquivSourceMipBridge IrqEquivUpdateFull SailBoardInputs SigEquiv
  ScalarAccessUpdateMip ScalarAccessSampledNoIrq ScalarAccessSourceBoardMacro
  ScalarAccessSourceRamTrace ScalarAccessFetchDataFrame ScalarAccessCounterGates
  ScalarAccessDirectTranslationCache ScalarAccessPmaRangeComposition
  ScalarAccessRetiredMacro ScalarAccessRetiredState ScalarAccessMacroObservation
  ScalarAccessBoardSoftwareMip ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardControls ScalarAccessBoardCachePostlude ScalarAccessBoardPostlude
  ScalarAccessBoardTranslationProfile PrivEquiv_MretSretMacro ScalarAccessActiveRvc
  ScalarAccessLoadState RvcAddiComposition ScalarAccessRvcControlDecode.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Lemma sail_misa_c_enabled_put_sail_nextpc s v :
  sail_misa_c_enabled s -> sail_misa_c_enabled (put_sail_nextpc s v).
Proof.
  intro H.
  unfold sail_misa_c_enabled, SailPostlude.sail_misa_reg, put_sail_nextpc in *.
  rewrite register_lookup_set_other by reflexivity.
  exact H.
Qed.

Local Lemma rvc_fetch_pc_even cfg h txns raw decoded tlb ic :
  fetch_instr_direct cfg h txns (FetchOk 2 raw decoded tlb ic) ->
  bv_bit (hart_pc h) 0 = false.
Proof. inversion 1; assumption. Qed.

Theorem scalar_sail_board_c_j_macro_frames_from_fetch `{FloatOps} ram_size sys h s step_no
    (half : word16) tlb' ic txns :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let imm21 := @Sail.sign_extend' 12 21 (rvc_jump_delta half) in
  let link := bv_add_Z (hart_pc h) 2 in
  let next_pc := bv_add (hart_pc h) (sext64 imm21) in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_write := write_xreg h_read rvc_x0 link in
  let retired := retire_to h_write next_pc in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_misa_c_enabled s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  bv_extract 0 2 half = Z_to_bv 2 1 ->
  bv_extract 13 3 half = Z_to_bv 3 5 ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 2 (zext32 half) (decode16 half) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_RVC half) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final /\
    scalar_board_controls_preserved s final /\
    ST.register_lookup sail_reservation_addr_reg final =
      ST.register_lookup sail_reservation_addr_reg s.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv imm21 link
    next_pc h_read h_write retired h_final sys_final Hboundary HS HC Hwait Hnone
    Hq Hf Hfetch_opcode Htrace_success Hcy Hir.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware].
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  set (sampled := sample_retirement_state s_irq).
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  pose proof (scalar_board_controls_through_irq_sample s) as Hsample_frame.
  assert (Hsample_cache : R_scalar_direct_translation_cache (hart_tlb h) sampled).
  { apply (scalar_direct_cache_lookup_frame (hart_tlb h) s); [|exact Hcache].
    unfold sampled. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).
  destruct (Hfetch_opcode sampled Hsample Hsample_cache
    (scalar_board_sv39_controls_frame s sampled Hsample_frame Hcontrols))
    as (Hsource_fetch & Hbus & fetched & tf & Hfetch & Hfetched_cache & Hframe).
  rewrite (source_rvc_jump_decode half Hq Hf) in Hsource_fetch.
  set (imm11 := rvc_jump_imm11 half).
  set (sail_insn := ST.C_J imm11).
  set (redirected := ST.JAL (imm21, ST.Regidx rvc_x0)).
  set (initial := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2)).
  set (jumped := put_sail_nextpc initial next_pc).
  set (body := sail_xwrite jumped rvc_x0 link).
  set (final := tick_clock_state (successful_try_step_state body)).
  destruct (scalar_fetch_data_hart_frame_at 2 h s_irq fetched initial tlb' ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hinitial & Hfall & Hinitial_frame).
  assert (Heven : bv_bit (hart_pc h) 0 = false).
  { exact (rvc_fetch_pc_even cfg h txns (zext32 half)
      (Some (I_JAL rvc_x0 (sext64 (rvc_jump_delta half)))) tlb' ic Hsource_fetch). }
  assert (Hfetched_misa : ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s).
  { rewrite Hframe by discriminate.
    unfold sampled, s_irq.
    now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. }
  assert (HC_fetched : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa fetched) = Z_to_bv 1 1).
    rewrite Hfetched_misa. exact HC. }
  assert (HC_initial : sail_misa_c_enabled initial).
  { unfold initial. apply sail_misa_c_enabled_put_sail_nextpc. exact HC_fetched. }
  assert (Htarget_even : @access_vec_dec 64 (bv_add (hart_pc h_read) (sext64 imm21)) 0 = Z_to_bv 1 0).
  { apply rvc_jump_target_even. exact Heven. }
  destruct (rvc_execute_jal_halfword_exact reject_effects h_read initial imm21 rvc_x0 2
    (fun T e st => eq_refl) (R_hart_pc _ _ Hinitial) (R_hart_xregs _ _ Hinitial)
    Hfall Htarget_even HC_initial) as (te & Hexec_regs).
  change (bv_add (hart_pc h_read) (sext64 imm21)) with next_pc in Hexec_regs.
  rewrite Hfall in Hexec_regs.
  assert (Hexec : sail_run handle (Sail.execute redirected) (initial, mem)
    Sail.RETIRE_SUCCESS (body, mem) te).
  { apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
    exact Hexec_regs. }
  assert (Hlower : Sail.execute sail_insn = ST.returnM (ST.ExecuteAs redirected)).
  { unfold sail_insn, redirected, imm21, imm11.
    rewrite sail_rvc_jump_redirect, rvc_jump_delta_concat.
    change (ST.Regidx rvc_x0) with Sail.zreg. reflexivity. }
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_scalar_run_hart_active_rvc_redirect board mem sampled fetched step_no half
    sail_insn redirected Sail.RETIRE_SUCCESS body false td [] tf te
    HC_fetched (sail_decode_c_j_runs reject_effects fetched half HC_fetched Hq Hf)
    Hlower Hdispatch Hreenter Hfetch Hlanding Hexec) as (tb & Hactive_run).
  set (info := active_rvc_redirect_info half sampled sail_insn redirected false).
  assert (Hbody : R_hart h_write body).
  { unfold body, h_write, jumped. now apply R_hart_write_xreg, R_hart_put_sail_nextpc. }
  assert (Hnext : sail_nextpc body = next_pc).
  { unfold body, jumped. rewrite xwrite_preserves_sail_nextpc. apply sail_nextpc_put_nextpc. }
  assert (Hjumped_frame : scalar_fetch_data_reg_frame (sample_retirement_state s_irq) jumped).
  { eapply scalar_fetch_data_reg_frame_trans; [exact Hinitial_frame|].
    unfold jumped. apply scalar_fetch_data_reg_frame_nextpc. }
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt).
  { apply (R_hart_active h_write body Hbody).
    unfold h_write, h_read, write_xreg. destruct (bool_decide (bv_unsigned rvc_x0 = 0)); exact Hwait. }
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hactive_irq.
  pose proof (R_hart_no_trigger_index h_write body Hbody) as Htrigger.
  destruct (sail_scalar_macro_retired_from_active board step_no false s mem s_irq body mem
    info ti tb Hirq Hactive_irq Hactive_run Hactive_body Htrigger) as (trace & Hmacro).
  assert (Houtcome : sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired).
  { eapply sail_scalar_macro_observes_active; try eassumption.
    rewrite (R_hart_active h s Hrel Hwait). reflexivity. }
  destruct (scalar_counter_gates_after_load_write cs s_irq jumped rvc_x0 link
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcy Hir Hjumped_frame) as [Hcycle Hretire].
  assert (Hcsr : hart_csr h_write = cs) by reflexivity.
  rewrite <- Hcsr in Hcycle, Hretire.
  pose proof (scalar_retire_to_hart_agrees h_write body Hbody Hcycle Hretire Htrigger) as Hfinal.
  change (R_hart (retire_to h_write (sail_nextpc body)) final) in Hfinal.
  rewrite Hnext in Hfinal.
  change (R_hart retired final) in Hfinal.
  assert (Hretired_empty : hart_sbuf retired = []).
  { exact (R_hart_sbuf_nil _ _ Hfinal). }
  assert (Hmain : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation HRetired txns) h_final ram).
  { replace txns with (txns ++ map drain_txn (hart_sbuf retired))
      by now rewrite Hretired_empty, app_nil_r.
    eapply LabeledMacro with (event := HBus txns) (h1 := retired) (b1 := ram).
    - exact Hbuffer.
    - apply LabeledBoundaryBus.
      eapply StepUsing_Jump with (ins := I_JAL rvc_x0 (sext64 (rvc_jump_delta half))) (rd := rvc_x0).
      + exact Hwait.
      + exact Hnone.
      + exact Hsource_fetch.
      + left. exists (sext64 (rvc_jump_delta half)). split; [reflexivity|].
        unfold next_pc, imm21. now rewrite sext64_sign_extend_21.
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
    exact (scalar_sail_board_ram_trace_routes ram_size). }
  assert (Hjumped_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r jumped = ST.register_lookup r s).
  { intros r Htlb Hnextpc Hinc Hreg.
    unfold jumped, initial, put_sail_nextpc.
    rewrite !register_lookup_set_other, Hframe by assumption.
    unfold sampled. rewrite sample_retirement_lookup_other by exact Hinc.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hdevices_final : R_sail_board_devices sys_final final).
  { apply (scalar_successful_postlude_ticks_board_devices sys).
    change (R_sail_board_devices sys (sail_xwrite jumped rvc_x0 link)).
    apply scalar_ram_load_wb_preserves_board_devices.
    destruct Hdev as [[Hmsip Hcmp Htime] Hsignals]. constructor.
    - constructor; rewrite Hjumped_lookup by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !Hjumped_lookup by (reflexivity || discriminate). }
  assert (Htlb_final : hart_tlb h_final = tlb').
  { unfold h_final, retired, h_write, h_read, retire_to, set_sbuf, set_pc, set_csr, write_xreg.
    destruct (bool_decide (bv_unsigned rvc_x0 = 0)); reflexivity. }
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Htlb_final. apply scalar_ram_load_clock_preserves_direct_cache.
    apply (scalar_direct_cache_lookup_frame tlb' fetched); [|exact Hfetched_cache].
    unfold jumped, initial, put_sail_nextpc. now rewrite !register_lookup_set_other by reflexivity. }
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin.
    change (ST.register_lookup r
      (tick_clock_state (successful_try_step_state (sail_xwrite jumped rvc_x0 link))) =
      ST.register_lookup r s).
    rewrite (scalar_board_controls_through_clock _ r Hin),
      (scalar_board_controls_through_xwrite _ _ _ r Hin).
    unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hjumped_lookup; reflexivity || discriminate. }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr h_final) final).
  { unfold h_final, retired, h_write, retire_to. cbn [set_sbuf set_pc set_csr hart_csr].
    eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
      [reflexivity|reflexivity| |].
    - unfold final, body, jumped, sail_mip_raw, r_mip.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia).
      unfold initial, put_sail_nextpc.
      rewrite !register_lookup_set_other, Hframe by (reflexivity || discriminate).
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final h_final final).
  { exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s
      h_final final ram trace Hschedule Hmacro eq_refl Hrelated_final Hdevices_final Hfinal_cache
      Hfinal_controls Hfinal_mip). }
  exists final, trace. split; [exact Hmain|]. split; [exact Hmacro|]. split; [exact Houtcome|].
  split; [exact Hexecution|]. split.
  - apply (scalar_macro_execution_boundary _ _ _ _ _ _ _ _ Hexecution). constructor; assumption.
  - split; [exact Hfinal_controls|].
    unfold final, body.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    replace (sail_xwrite jumped rvc_x0 link) with jumped by (unfold sail_xwrite; cbn; reflexivity).
    apply Hjumped_lookup; reflexivity || discriminate.
Qed.
