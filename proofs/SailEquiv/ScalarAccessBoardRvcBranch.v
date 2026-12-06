(** * Macro-frame retirement for RV64 compressed branches C.BEQZ and C.BNEZ *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode IntArith FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus SailIrqUpdate ClockBridge PCBridge
  XRegBridge SeqMacroOutcome BoundaryOutcomeAgreement BareFetch StoreBuffer
  JumpAlignment LrScEquiv FenceEquiv TryStepSuccess IrqEquivActive
  IrqEquivTimerProfile IrqEquivSourceMipBridge IrqEquivUpdateFull SailBoardInputs SigEquiv
  ScalarAccessUpdateMip ScalarAccessSampledNoIrq ScalarAccessSourceBoardMacro
  ScalarAccessSourceRamTrace ScalarAccessFetchDataFrame ScalarAccessCounterGates
  ScalarAccessDirectTranslationCache ScalarAccessPmaRangeComposition
  ScalarAccessRetiredMacro ScalarAccessRetiredState ScalarAccessMacroObservation
  ScalarAccessBoardSoftwareMip ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardControls ScalarAccessBoardCachePostlude ScalarAccessBoardPostlude
  ScalarAccessBoardTranslationProfile PrivEquiv_MretSretMacro ScalarAccessActiveRvc
  RvcAddiComposition ExecEquiv_Branch ScalarAccessRvcControlDecode.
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

Theorem scalar_sail_board_c_zero_branch_macro_frames_from_fetch `{FloatOps} ram_size sys h s step_no
    (half : word16) (neq : bool) tlb' ic txns :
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
  let imm13 := @Sail.sign_extend' 9 13 (rvc_branch_delta half) in
  let rs1 := rvc_reg (bv_extract 7 3 half) in
  let op := if neq then ST.BNE else ST.BEQ in
  let h_read := set_icache (set_tlb h tlb') ic in
  let taken := eval_branch (vm_bop op) (read_xreg h_read rs1) (read_xreg h_read rvc_x0) in
  let next_pc := if taken then bv_add (hart_pc h_read) (sext64 imm13) else bv_add_Z (hart_pc h) 2 in
  let retired := retire_to h_read next_pc in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_misa_c_enabled s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  bv_extract 0 2 half = Z_to_bv 2 1 ->
  bv_extract 13 3 half = Z_to_bv 3 (if neq then 7 else 6) ->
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
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv imm13 rs1 op
    h_read taken next_pc retired h_final sys_final Hboundary HS HC Hwait Hnone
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
  rewrite (source_rvc_zero_branch_decode half neq Hq Hf) in Hsource_fetch.
  set (imm8 := rvc_branch_imm8 half).
  set (sail_insn := if neq then ST.C_BNEZ (imm8, ST.Cregidx (bv_extract 7 3 half))
                           else ST.C_BEQZ (imm8, ST.Cregidx (bv_extract 7 3 half))).
  set (redirected := ST.BTYPE (imm13, ST.Regidx rvc_x0, ST.Regidx rs1, op)).
  set (initial := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2)).
  set (body := if taken then put_sail_nextpc initial (bv_add (hart_pc h_read) (sext64 imm13)) else initial).
  set (final := tick_clock_state (successful_try_step_state body)).
  destruct (scalar_fetch_data_hart_frame_at 2 h s_irq fetched initial tlb' ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hinitial & Hfall & Hinitial_frame).
  assert (Heven : bv_bit (hart_pc h) 0 = false).
  { exact (rvc_fetch_pc_even cfg h txns (zext32 half)
      (Some (I_Branch (if neq then BrNE else BrEQ) rs1 rvc_x0 (sext64 (rvc_branch_delta half))))
      tlb' ic Hsource_fetch). }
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
  assert (Htarget_even : taken = true ->
    @access_vec_dec 64 (bv_add (hart_pc h_read) (sext64 imm13)) 0 = Z_to_bv 1 0).
  { intros _. apply rvc_branch_target_even. exact Heven. }
  destruct (rvc_execute_branch_halfword_exact reject_effects h_read initial imm13 rs1 rvc_x0 op 2
    (fun T e st => eq_refl) (R_hart_pc _ _ Hinitial) (R_hart_xregs _ _ Hinitial)
    Hfall Htarget_even (fun _ => HC_initial)) as (te & Hexec_regs).
  change (eval_branch (vm_bop op) (read_xreg h_read rs1) (read_xreg h_read rvc_x0))
    with taken in Hexec_regs.
  assert (Hexec : sail_run handle (Sail.execute redirected) (initial, mem)
    Sail.RETIRE_SUCCESS (body, mem) te).
  { apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
    exact Hexec_regs. }
  assert (Hlower : Sail.execute sail_insn = ST.returnM (ST.ExecuteAs redirected)).
  { unfold sail_insn, redirected, imm13, imm8, op, rs1.
    rewrite sail_rvc_zero_branch_redirect, rvc_branch_delta_concat, sail_creg2reg_idx_eq.
    change (ST.Regidx rvc_x0) with Sail.zreg.
    destruct neq; reflexivity. }
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_scalar_run_hart_active_rvc_redirect board mem sampled fetched step_no half
    sail_insn redirected Sail.RETIRE_SUCCESS body false td [] tf te
    HC_fetched (sail_decode_c_zero_branch_runs reject_effects fetched half neq HC_fetched Hq Hf)
    Hlower Hdispatch Hreenter Hfetch Hlanding Hexec) as (tb & Hactive_run).
  set (info := active_rvc_redirect_info half sampled sail_insn redirected false).
  assert (Hbody : R_hart h_read body).
  { unfold body. destruct taken; [now apply R_hart_put_sail_nextpc | exact Hinitial]. }
  assert (Hnext : sail_nextpc body = next_pc).
  { unfold body, next_pc. destruct taken; [apply sail_nextpc_put_nextpc | exact Hfall]. }
  assert (Hbody_lookup_other : forall r,
    r <> sail_nextpc_reg -> ST.register_lookup r body = ST.register_lookup r initial).
  { intros r Hneq. unfold body. destruct taken; [|reflexivity].
    unfold put_sail_nextpc. apply register_lookup_set_other.
    now apply FenceEquiv.register_beq_false_of_neq. }
  assert (Hbody_frame : scalar_fetch_data_reg_frame (sample_retirement_state s_irq) body).
  { intros r Htlb Hneq. rewrite Hbody_lookup_other by exact Hneq. now apply Hinitial_frame. }
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt).
  { exact (R_hart_active h_read body Hbody Hwait). }
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hactive_irq.
  pose proof (R_hart_no_trigger_index h_read body Hbody) as Htrigger.
  destruct (sail_scalar_macro_retired_from_active board step_no false s mem s_irq body mem
    info ti tb Hirq Hactive_irq Hactive_run Hactive_body Htrigger) as (trace & Hmacro).
  assert (Houtcome : sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired).
  { eapply sail_scalar_macro_observes_active; try eassumption.
    rewrite (R_hart_active h s Hrel Hwait). reflexivity. }
  destruct (scalar_counter_gates_after_fetch_data cs s_irq body
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcy Hir Hbody_frame) as [Hcycle Hretire].
  pose proof (scalar_retire_to_hart_agrees h_read body Hbody Hcycle Hretire Htrigger) as Hfinal.
  change (R_hart (retire_to h_read (sail_nextpc body)) final) in Hfinal.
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
      assert (Hop_eq : vm_bop op = (if neq then BrNE else BrEQ)).
      { unfold op. destruct neq; reflexivity. }
      assert (Htaken_eq : taken =
        eval_branch (if neq then BrNE else BrEQ) (read_xreg h rs1) (read_xreg h rvc_x0)).
      { unfold taken. rewrite Hop_eq. reflexivity. }
      assert (Hnext_eq : next_pc =
        if eval_branch (if neq then BrNE else BrEQ) (read_xreg h rs1) (read_xreg h rvc_x0)
        then bv_add (hart_pc h) (sext64 (rvc_branch_delta half))
        else bv_add_Z (hart_pc h) 2).
      { unfold next_pc. rewrite <- Htaken_eq.
        destruct taken; [|reflexivity].
        unfold imm13. now rewrite sext64_sign_extend_13. }
      change retired with (retire_to h_read next_pc).
      rewrite Hnext_eq.
      eapply StepUsing_Branch with
        (op := if neq then BrNE else BrEQ) (rs1 := rs1) (rs2 := rvc_x0)
        (imm := sext64 (rvc_branch_delta half)).
      + exact Hwait.
      + exact Hnone.
      + exact Hsource_fetch.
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
  assert (Hbody_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r body = ST.register_lookup r s).
  { intros r Htlb Hnextpc Hinc Hreg.
    rewrite Hbody_lookup_other by (intros Heq; subst r; discriminate).
    unfold initial, put_sail_nextpc.
    rewrite register_lookup_set_other, Hframe by assumption.
    unfold sampled. rewrite sample_retirement_lookup_other by exact Hinc.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hdevices_final : R_sail_board_devices sys_final final).
  { apply (scalar_successful_postlude_ticks_board_devices sys).
    destruct Hdev as [[Hmsip Hcmp Htime] Hsignals]. constructor.
    - constructor; rewrite Hbody_lookup by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !Hbody_lookup by (reflexivity || discriminate). }
  assert (Htlb_final : hart_tlb h_final = tlb') by reflexivity.
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Htlb_final. apply scalar_ram_store_clock_preserves_direct_cache.
    apply (scalar_direct_cache_lookup_frame tlb' fetched); [|exact Hfetched_cache].
    rewrite Hbody_lookup_other by discriminate.
    unfold initial, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin. unfold final. rewrite (scalar_board_controls_through_clock _ r Hin).
    unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hbody_lookup; reflexivity || discriminate. }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr h_final) final).
  { unfold h_final, retired, h_read, retire_to. cbn [set_sbuf set_pc set_csr hart_csr].
    eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
      [reflexivity|reflexivity| |].
    - unfold final, sail_mip_raw, r_mip.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite Hbody_lookup_other by discriminate.
      unfold initial, put_sail_nextpc.
      rewrite register_lookup_set_other, Hframe by (reflexivity || discriminate).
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
    unfold final.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    apply Hbody_lookup; reflexivity || discriminate.
Qed.
