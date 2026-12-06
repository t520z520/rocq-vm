(** * Clocked board execution of symbolic MCAUSE and SCAUSE CSRRW *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords Instances.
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
  ScalarAccessFetchDataFrame ScalarAccessCounterGates ScalarAccessBoardBareFetch PrivEquiv_MretSretMacro
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  MisaPreservation ScalarAccessPaging Bitfield CsrComposition CsrEquiv_PlainRw
  ScalarAccessCauseWrite CsrEquiv_TrapCsrs CsrEquiv_SepcScause MachineRegisterEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Instance scalar_board_cause_regidx_eq : EqDecision ST.regidx := ST.Decidable_eq_regidx.

Local Lemma scalar_cause_csr_frame cs cs' supervisor value :
  csr_write cs PrivM (scalar_cause_addr supervisor) value = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit cs /\
  csr_mip_sw cs' = csr_mip_sw cs /\ sstc_enabled cs' = sstc_enabled cs.
Proof. destruct supervisor; intros Hwrite; inversion Hwrite; repeat split. Qed.

Local Lemma scalar_read_cause_machine cfg cs irqs mtime supervisor :
  csr_read cfg cs PrivM irqs mtime (scalar_cause_addr supervisor) =
  Some (scalar_cause_get cs supervisor).
Proof. destruct supervisor; vm_compute; reflexivity. Qed.

Definition scalar_csrrw_cause_old h supervisor (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
  else scalar_cause_get (hart_csr h) supervisor.

Local Lemma scalar_csrrw_cause_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic supervisor rs1 rd cs' :
  let addr := scalar_cause_addr supervisor in
  let h_read := set_icache (set_tlb h tlb) ic in
  let old := scalar_csrrw_cause_old h supervisor rd in
  let h_write := write_xreg (set_csr h_read cs') rd old in
  let next := bv_add_Z (hart_pc h) 4 in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  csr_write (hart_csr h) PrivM addr (read_xreg h rs1) = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (I_CSRReg CsrRW rd rs1 addr)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to h_write next).
Proof.
  intros addr h_read old h_write next Hpriv Hwait Hnone Hwrite Hfetch.
  assert (Hretire : retire_csr_to (hart_csr h) addr true h_write next = retire_to h_write next).
  { pose proof (proj1 (scalar_cause_csr_frame _ _ _ _ Hwrite)) as Hcount.
    unfold retire_csr_to, retire_to, bump_counters, h_write.
    rewrite MisaPreservation.write_xreg_preserves_csr.
    cbn [set_csr hart_csr]. rewrite <- Hcount.
    unfold addr. destruct supervisor; reflexivity. }
  assert (Hlatch : csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs' = cs').
  { unfold addr. destruct supervisor; reflexivity. }
  rewrite <- Hretire. unfold h_write. rewrite <- Hlatch.
  eapply StepUsing_CSR with (op := CsrRW) (ins := I_CSRReg CsrRW rd rs1 addr)
    (rd := rd) (src_v := read_xreg h rs1) (do_write := true) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - left. exists rs1. repeat split.
  - unfold old, scalar_csrrw_cause_old.
    destruct (bool_decide (bv_unsigned rd = 0)); [reflexivity|].
    rewrite Hpriv. apply scalar_read_cause_machine.
  - now rewrite Hpriv.
Qed.

Local Lemma scalar_cause_hart_lookup h s supervisor :
  R_hart h s -> R_scalar_cause (hart_csr h) s supervisor.
Proof.
  intros Hrel. unfold R_scalar_cause, scalar_cause_lookup.
  destruct supervisor; cbn [scalar_cause_reg scalar_cause_get].
  - exact (R_hart_scause _ _ Hrel).
  - exact (R_mc_mcause _ _ (R_hart_machine_csrs _ _ Hrel)).
Qed.

Local Lemma scalar_cause_lookup_xreg_other supervisor r x :
  sail_xreg r = Some x ->
  ST.register_beq (ST.R_bitvector_64 x) (ST.R_bitvector_64 (scalar_cause_reg supervisor)) = false.
Proof.
  intro Hx. apply register_bitvector_64_beq_false.
  pose proof (sail_xreg_ordinal_range r x Hx).
  destruct supervisor; cbn [scalar_cause_reg ST.num_of_register_bitvector_64]; lia.
Qed.

Local Lemma scalar_cause_set_hart_frame h s supervisor v cs' :
  R_hart h s ->
  csr_write (hart_csr h) PrivM (scalar_cause_addr supervisor) v = Some cs' ->
  R_hart (set_csr h cs') (scalar_cause_set s supervisor (scalar_cause_get cs' supervisor)).
Proof.
  intros Hrel Hwrite.
  destruct Hrel as [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  assert (Hx' : R_xregs (set_csr h cs') (scalar_cause_set s supervisor (scalar_cause_get cs' supervisor))).
  { intro r. specialize (Hx r).
    unfold sail_xread, scalar_cause_set in *.
    destruct (sail_xreg r) as [x|] eqn:Hr; [|exact Hx].
    rewrite register_lookup_set_other by now apply scalar_cause_lookup_xreg_other with (r := r).
    exact Hx. }
  destruct supervisor; inversion Hwrite; subst cs'; constructor.
  all: unfold scalar_cause_set; cbn [scalar_cause_reg scalar_cause_get].
  all: try solve [exact Hx'].
  all: try solve [unfold R_pc, sail_pc in *; rewrite register_lookup_set_other by reflexivity; exact Hpc].
  all: try solve [unfold R_privilege in *; rewrite register_lookup_set_other by reflexivity; exact Hpriv].
  all: try solve [destruct Hmc; constructor;
    first [rewrite register_lookup_set_same; reflexivity | rewrite register_lookup_set_other by reflexivity; assumption]].
  all: try solve [destruct Hsc; constructor;
    first [rewrite register_lookup_set_same; reflexivity | rewrite register_lookup_set_other by reflexivity; assumption]].
  all: try solve [destruct Hextra; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [destruct Hcnt; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [unfold R_counter_inhibit in *; rewrite register_lookup_set_other by reflexivity; exact Hci].
  all: try solve [intro r; unfold sail_fread; rewrite register_lookup_set_other;
    [apply Hfr|apply register_bitvector_64_beq_false; pose proof (sail_freg_num_range r);
      cbn [ST.num_of_register_bitvector_64]; lia]].
  all: try solve [unfold R_fcsr in *; rewrite register_lookup_set_other by reflexivity; exact Hfcsr].
  all: try solve [destruct Hpmp as [Hcfg Haddr]; constructor; intro i;
    [unfold sail_pmpcfg_at | unfold sail_pmpaddr_at]; rewrite register_lookup_set_other by reflexivity;
    [exact (Hcfg i) | exact (Haddr i)]].
  all: try solve [unfold R_wait, sail_hart_state in *; rewrite register_lookup_set_other by reflexivity; exact Hwait].
  all: destruct Hb; constructor; try rewrite register_lookup_set_other by reflexivity; assumption.
Qed.

Local Lemma scalar_board_cause_rd_zero rd :
  Instances.generic_eq (ST.Regidx rd) Sail.zreg = bool_decide (bv_unsigned rd = 0).
Proof.
  unfold Instances.generic_eq. apply bool_decide_ext.
  assert (Hzreg : Sail.zreg = ST.Regidx (Z_to_bv 5 0)).
  { unfold Sail.zreg. f_equal; apply bv_eq; reflexivity. }
  rewrite Hzreg. split.
  - intro Heq. injection Heq as Heq. now rewrite Heq.
  - intro Hz. f_equal. apply bv_eq. exact Hz.
Qed.

Local Lemma scalar_sail_cause_body board mem h s supervisor rs1 rd cs' :
  let old := scalar_csrrw_cause_old h supervisor rd in
  let changed := scalar_cause_set s supervisor (scalar_cause_get cs' supervisor) in
  let body := sail_xwrite changed rd old in
  R_hart h s ->
  hart_priv h = PrivM ->
  (supervisor = true -> exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  csr_write (hart_csr h) PrivM (scalar_cause_addr supervisor) (read_xreg h rs1) = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (ST.CSRReg (scalar_cause_addr supervisor, ST.Regidx rs1, ST.Regidx rd, ST.CSRRW)))
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd old) body /\
  sail_nextpc body = sail_nextpc s.
Proof.
  intros old changed body Hrel Hmachine HS Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  pose proof (scalar_cause_hart_lookup h s supervisor Hrel) as Hold.
  unfold R_scalar_cause in Hold.
  destruct (scalar_execute_cause_csrrw_runs reject_effects s supervisor rs1 rd Hpriv HS) as (tr & Hrun).
  rewrite <- (R_hart_xregs _ _ Hrel rs1), Hold,
    <- (scalar_source_cause_write_value _ _ _ _ Hwrite), scalar_board_cause_rd_zero in Hrun.
  assert (Hzero : Sail.zeros' 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
  rewrite Hzero in Hrun.
  split.
  - exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - unfold body, changed. split.
    + apply R_hart_write_xreg. now apply scalar_cause_set_hart_frame with (v := read_xreg h rs1).
    + rewrite xwrite_preserves_sail_nextpc. unfold sail_nextpc, scalar_cause_set.
      rewrite register_lookup_set_other by (destruct supervisor; reflexivity). reflexivity.
Qed.

Theorem scalar_sail_board_cause_csrrw_macro_from_fetch `{FloatOps} ram_size sys h s step_no
    (rs1 rd : reg_id) (supervisor : bool) tlb' ic txns cs' :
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
  let raw := encode_csr_reg (scalar_cause_addr supervisor) rs1 rd ST.CSRRW in
  let sail_insn := ST.CSRReg (scalar_cause_addr supervisor, ST.Regidx rs1, ST.Regidx rd, ST.CSRRW) in
  let old := scalar_csrrw_cause_old h supervisor rd in
  let next_pc := bv_add_Z (hart_pc h) 4 in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_write := write_xreg (set_csr h_read cs') rd old in
  let retired := retire_to h_write next_pc in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  hart_priv h = PrivM ->
  csr_write cs PrivM (scalar_cause_addr supervisor) (read_xreg h rs1) = Some cs' ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (I_CSRReg CsrRW rd rs1 (scalar_cause_addr supervisor))) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace decode_trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace) ->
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
    sail_pc final = next_pc /\
    sail_xread final rd = old /\
    scalar_cause_lookup final supervisor = scalar_cause_get cs' supervisor.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv raw sail_insn old next_pc
    h_read h_write retired h_final sys_final Hboundary HS Hwait Hnone Hmachine Hwrite
    Hfetch_opcode Htrace_success Hcy Hir.
  destruct (scalar_cause_csr_frame _ _ _ _ Hwrite) as (Hcount & Hsw & Hiom).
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
  assert (Hsample_misa : ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s).
  { unfold sampled, s_irq.
    now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. }
  destruct (Hfetch_opcode sampled Hsample Hsample_cache
    (scalar_board_sv39_controls_frame s sampled Hsample_frame Hcontrols))
    as (Hsource_fetch & Hbus & fetched & tf & tdecode & Hfetch & Hfetched_cache & Hframe & Hdecode_regs).
  set (initial := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  set (changed := scalar_cause_set initial supervisor (scalar_cause_get cs' supervisor)).
  assert (Hstate_frame : forall r,
    ST.register_beq r (ST.R_bitvector_64 (scalar_cause_reg supervisor)) = false ->
    ST.register_lookup r changed = ST.register_lookup r initial).
  { intros r Hneq. unfold changed, scalar_cause_set. now apply register_lookup_set_other. }
  set (body := sail_xwrite changed rd old).
  set (final := tick_clock_state (successful_try_step_state body)).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched initial tlb' ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hinitial & Hfall & Hinitial_frame).
  assert (Hmisa_initial : ST.register_lookup sail_r_misa initial = ST.register_lookup sail_r_misa s).
  { unfold initial, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    rewrite Hframe by discriminate. exact Hsample_misa. }
  assert (HS_body : supervisor = true -> exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled ST.Ext_S) initial true initial tr).
  { intros _. exact (Ext_S_true_runs reject_effects initial _ Hmisa_initial HS). }
  destruct (scalar_sail_cause_body board mem h_read initial supervisor rs1 rd cs'
    Hinitial Hmachine HS_body Hwrite) as ((te & Hexec) & Hbody & Hnext).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hdecode_regs) as Hdecode.
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_base handle
    ltac:(intros T e [regs memory]; reflexivity) ltac:(intros; reflexivity)
    ltac:(intros; reflexivity)
    sampled mem fetched mem fetched mem body mem step_no raw sail_insn
    false td [] tf tdecode te (outcome := Sail.RETIRE_SUCCESS)
    Hdispatch Hreenter Hfetch Hdecode Hlanding I Hexec) as (tb & Hactive_run).
  set (info := active_base_instruction_info sampled raw sail_insn false).
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt).
  { apply (R_hart_active h_write body Hbody).
    unfold h_write, h_read, write_xreg, set_csr. destruct (bool_decide (bv_unsigned rd = 0)); exact Hwait. }
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hactive_irq.
  pose proof (R_hart_no_trigger_index h_write body Hbody) as Htrigger.
  destruct (sail_scalar_macro_retired_from_active board step_no false s mem s_irq body mem
    info ti tb Hirq Hactive_irq Hactive_run Hactive_body Htrigger) as (trace & Hmacro).
  assert (Houtcome : sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired).
  { eapply sail_scalar_macro_observes_active; try eassumption.
    rewrite (R_hart_active h s Hrel Hwait). reflexivity. }
  destruct (scalar_counter_gates_after_fetch_data cs s_irq initial
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcy Hir Hinitial_frame) as [Hcycle0 Hretire0].
  assert (Hcsr : hart_csr h_write = cs').
  { unfold h_write. rewrite MisaPreservation.write_xreg_preserves_csr. reflexivity. }
  assert (Hcycle : clock_gate body (ST.register_lookup sail_priv_reg body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h_write)) 0)).
  { rewrite Hcsr, Hcount.
    change (clock_gate (sail_xwrite changed rd old)
      (ST.register_lookup sail_priv_reg (sail_xwrite changed rd old)) =
      negb (bv_bit (csr_mcountinhibit cs) 0)).
    unfold clock_gate.
    rewrite (sail_xwrite_lookup_other_number changed rd old ST.mcyclecfg) by
      (cbn [ST.num_of_register_bitvector_64]; lia).
    rewrite (sail_xwrite_lookup_other_bucket changed rd old sail_priv_reg) by (intros; discriminate).
    rewrite (sail_xwrite_lookup_other_bucket changed rd old sail_mcountinhibit_reg) by
      (intros; discriminate).
    rewrite !Hstate_frame by (destruct supervisor; reflexivity).
    exact Hcycle0. }
  assert (Hretire : ST.register_lookup sail_minstret_increment_reg body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h_write)) 2)).
  { rewrite Hcsr, Hcount.
    change (ST.register_lookup sail_minstret_increment_reg (sail_xwrite changed rd old) =
      negb (bv_bit (csr_mcountinhibit cs) 2)).
    rewrite (sail_xwrite_lookup_other_bucket changed rd old sail_minstret_increment_reg) by
      (intros; discriminate).
    rewrite Hstate_frame by (destruct supervisor; reflexivity).
    exact Hretire0. }
  pose proof (scalar_retire_to_hart_agrees h_write body Hbody Hcycle Hretire Htrigger) as Hfinal.
  change (R_hart (retire_to h_write (sail_nextpc body)) final) in Hfinal.
  change (sail_nextpc body = sail_nextpc initial) in Hnext. rewrite Hnext, Hfall in Hfinal.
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
      exact (scalar_csrrw_cause_source_retires cfg irqs mtime h txns raw tlb' ic supervisor rs1 rd cs'
        Hmachine Hwait Hnone Hwrite Hsource_fetch).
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
  assert (Hchanged_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r (ST.R_bitvector_64 (scalar_cause_reg supervisor)) = false ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r changed = ST.register_lookup r s).
  { intros r Htlb Hms Hnextpc Hinc Hreg.
    rewrite Hstate_frame by exact Hms. unfold initial, put_sail_nextpc.
    rewrite register_lookup_set_other, Hframe by assumption.
    unfold sampled. rewrite sample_retirement_lookup_other by exact Hinc.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hdevices_final : R_sail_board_devices sys_final final).
  { apply (scalar_successful_postlude_ticks_board_devices sys).
    change (R_sail_board_devices sys (sail_xwrite changed rd old)).
    apply scalar_ram_load_wb_preserves_board_devices.
    destruct Hdev as [[Hmsip Hcmp Htime] Hsignals]. constructor.
    - constructor; rewrite Hchanged_lookup by (destruct supervisor; reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !Hchanged_lookup by (destruct supervisor; reflexivity || discriminate). }
  assert (Htlb_final : hart_tlb h_final = tlb').
  { unfold h_final, retired, h_write, h_read, retire_to, set_sbuf, set_pc, set_csr, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Htlb_final. apply scalar_ram_load_clock_preserves_direct_cache.
    apply (scalar_direct_cache_lookup_frame tlb' fetched); [|exact Hfetched_cache].
    rewrite Hstate_frame by (destruct supervisor; reflexivity). unfold initial, put_sail_nextpc.
    now rewrite register_lookup_set_other by reflexivity. }
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin.
    change (ST.register_lookup r
      (tick_clock_state (successful_try_step_state (sail_xwrite changed rd old))) =
      ST.register_lookup r s).
    rewrite (scalar_board_controls_through_clock _ r Hin),
      (scalar_board_controls_through_xwrite _ _ _ r Hin).
    unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hchanged_lookup; destruct supervisor; reflexivity || discriminate. }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr h_final) final).
  { unfold h_final, retired, h_write, retire_to. cbn [set_sbuf set_pc set_csr hart_csr].
    rewrite MisaPreservation.write_xreg_preserves_csr.
    eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
      [exact Hsw | exact Hiom | |].
    - change (sail_mip_raw
        (tick_clock_state (successful_try_step_state (sail_xwrite changed rd old))) = sail_mip_raw s_irq).
      unfold sail_mip_raw, r_mip.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia).
      rewrite Hstate_frame by (destruct supervisor; reflexivity). unfold initial, put_sail_nextpc.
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
  - split.
    + symmetry. exact (R_hart_pc _ _ Hrelated_final).
    + split.
      * rewrite <- (R_hart_xregs _ _ Hrelated_final rd).
        unfold read_xreg, old, scalar_csrrw_cause_old.
        destruct (bool_decide (bv_unsigned rd = 0)) eqn:Hrd_zero; [reflexivity|].
        unfold h_final, retired, h_write, retire_to, set_sbuf, set_pc, set_csr, write_xreg.
        cbv [old scalar_csrrw_cause_old]. rewrite !Hrd_zero. cbn. first [reflexivity | now rewrite bool_decide_true].
      * pose proof (scalar_cause_hart_lookup h_final final supervisor Hrelated_final) as Hcause.
        unfold R_scalar_cause in Hcause. rewrite Hcause.
        unfold h_final, retired, retire_to.
        cbn [set_sbuf set_pc set_csr hart_csr bump_counters bump_counters_with set_counters].
        rewrite Hcsr. destruct supervisor; reflexivity.
Qed.
