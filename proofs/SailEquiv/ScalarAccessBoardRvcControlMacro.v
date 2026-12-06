(** * Generic clocked macro retirement for RV64 compressed control-flow *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus SailIrqUpdate ClockBridge PCBridge
  XRegBridge SeqMacroOutcome BoundaryOutcomeAgreement BareFetch StoreBuffer
  LrScEquiv FenceEquiv TryStepSuccess IrqEquivActive WfiBoundary
  IrqEquivTimerProfile IrqEquivSourceMipBridge IrqEquivUpdateFull SailBoardInputs SigEquiv
  ScalarAccessUpdateMip ScalarAccessSampledNoIrq ScalarAccessSourceBoardMacro
  ScalarAccessSourceRamTrace ScalarAccessFetchDataFrame ScalarAccessCounterGates ScalarAccessLoadState
  ScalarAccessDirectTranslationCache ScalarAccessPmaRangeComposition
  ScalarAccessRetiredMacro ScalarAccessRetiredState ScalarAccessMacroObservation
  ScalarAccessBoardSoftwareMip ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardControls ScalarAccessBoardCachePostlude ScalarAccessBoardPostlude
  ScalarAccessBoardTranslationProfile PrivEquiv_MretSretMacro ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardReservationProfile.
From RocqVMProofs.SailEquiv Require SailPostlude MisaPreservation.

Import ListNotations.
Open Scope Z_scope.

Local Lemma rvc_fetch_pc_even cfg h txns raw decoded tlb ic :
  fetch_instr_direct cfg h txns (FetchOk 2 raw decoded tlb ic) ->
  bv_bit (hart_pc h) 0 = false.
Proof. inversion 1; assumption. Qed.

Theorem scalar_sail_board_clocked_rvc_control_with_link_from_fetch `{FloatOps} ram_size sys h s step_no
    (source_insn : Instr) (sail_insn : ST.instruction)
    (half : word16) (rd : reg_id) (next_pc : word64) tlb' ic txns :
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
  let h_read := set_icache (set_tlb h tlb') ic in
  let link := bv_add_Z (hart_pc h) 2 in
  let h_write := write_xreg h_read rd link in
  let retired := retire_to h_write next_pc in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 2 (zext32 half) (Some source_insn) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_RVC half) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  (forall sampled fetched body td tf te,
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) ->
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
    sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) td ->
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_RVC half) (fetched, mem) tf ->
    sail_run handle (Sail.execute sail_insn)
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2), mem)
      Sail.RETIRE_SUCCESS (body, mem) te ->
    exists info tr, sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem) (ST.Step_Execute (Sail.RETIRE_SUCCESS, info)) (body, mem) tr) ->
  (forall initial,
    R_hart h_read initial ->
    sail_nextpc initial = link ->
    ST.register_lookup sail_r_misa initial = ST.register_lookup sail_r_misa s ->
    bv_bit (hart_pc h) 0 = false ->
    exists body trace,
      sail_run (with_registers reject_effects) (Sail.execute sail_insn)
        initial Sail.RETIRE_SUCCESS (sail_xwrite body rd link) trace /\
      R_hart h_read body /\
      sail_nextpc body = next_pc /\
      (forall r, r <> sail_nextpc_reg -> ST.register_lookup r body = ST.register_lookup r initial)) ->
  (fetch_instr_direct cfg h txns (FetchOk 2 (zext32 half) (Some source_insn) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired) ->
  Forall scalar_ram_load_store_success txns ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv h_read link h_write retired h_final
    sys_final [Hprofile Hreservation] Hwait Hnone Hfetch_opcode Hactive Hexecute Hsource Htrace_success.
  pose proof (proj1 (proj1 Hprofile)) as Hboundary.
  destruct (scalar_board_reachable_profile_guards sys h s Hprofile)
    as (Hzero & _ & _ & _ & _ & _ & _ & _ & HS & _).
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { unfold s_irq. destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq (ST.register_lookup sail_priv_reg s_irq)
    Hzero_irq) as [Hcy Hir].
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
  set (initial := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2)).
  destruct (scalar_fetch_data_hart_frame_at 2 h s_irq fetched initial tlb' ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hinitial & Hfall & Hinitial_frame).
  assert (Heven : bv_bit (hart_pc h) 0 = false).
  { exact (rvc_fetch_pc_even cfg h txns (zext32 half) (Some source_insn) tlb' ic Hsource_fetch). }
  assert (Hfetched_misa : ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s).
  { rewrite Hframe by discriminate.
    unfold sampled, s_irq.
    now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. }
  assert (Hinitial_misa : ST.register_lookup sail_r_misa initial = ST.register_lookup sail_r_misa s).
  { unfold initial, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    exact Hfetched_misa. }
  destruct (Hexecute initial Hinitial Hfall Hinitial_misa Heven)
    as (before_write & te & Hexec_regs & Hrelated_before_write & Hnext_before_write & Hbefore_write_other).
  set (body := sail_xwrite before_write rd link).
  assert (Hbody : R_hart h_write body).
  { unfold h_write, body. now apply R_hart_write_xreg. }
  assert (Hnext : sail_nextpc body = next_pc).
  { unfold body. now rewrite xwrite_preserves_sail_nextpc. }
  assert (Hwait_write : hart_wait h_write = false).
  { unfold h_write, h_read, write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); exact Hwait. }
  set (final := tick_clock_state (successful_try_step_state body)).
  assert (Hexec : sail_run handle (Sail.execute sail_insn) (initial, mem)
    Sail.RETIRE_SUCCESS (body, mem) te).
  { apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
    exact Hexec_regs. }
  destruct (Hactive sampled fetched body td tf te Hframe Hfetched_misa Hlanding
    Hdispatch Hfetch Hexec) as (info & tb & Hactive_run).
  assert (Hbefore_write_frame : scalar_fetch_data_reg_frame (sample_retirement_state s_irq) before_write).
  { intros r Htlb Hneq. rewrite Hbefore_write_other by exact Hneq. now apply Hinitial_frame. }
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt).
  { exact (R_hart_active h_write body Hbody Hwait_write). }
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hactive_irq.
  pose proof (R_hart_no_trigger_index h_write body Hbody) as Htrigger.
  destruct (sail_scalar_macro_retired_from_active board step_no false s mem s_irq body mem
    info ti tb Hirq Hactive_irq Hactive_run Hactive_body Htrigger) as (trace & Hmacro).
  assert (Houtcome : sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired).
  { eapply sail_scalar_macro_observes_active; try eassumption.
    rewrite (R_hart_active h s Hrel Hwait). reflexivity. }
  destruct (scalar_counter_gates_after_load_write cs s_irq before_write rd link
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcy Hir Hbefore_write_frame) as [Hcycle Hretire].
  assert (Hcsr : hart_csr h_write = cs).
  { unfold h_write. rewrite MisaPreservation.write_xreg_preserves_csr. reflexivity. }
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
    - apply LabeledBoundaryBus. exact (Hsource Hsource_fetch).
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
  assert (Hbefore_write_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r before_write = ST.register_lookup r s).
  { intros r Htlb Hnextpc Hinc Hreg.
    rewrite Hbefore_write_other by (intros Heq; subst r; discriminate).
    unfold initial, put_sail_nextpc.
    rewrite register_lookup_set_other, Hframe by assumption.
    unfold sampled. rewrite sample_retirement_lookup_other by exact Hinc.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hdevices_final : R_sail_board_devices sys_final final).
  { apply (scalar_successful_postlude_ticks_board_devices sys).
    unfold body. apply scalar_ram_load_wb_preserves_board_devices.
    destruct Hdev as [[Hmsip Hcmp Htime] Hsignals]. constructor.
    - constructor; rewrite Hbefore_write_lookup by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !Hbefore_write_lookup by (reflexivity || discriminate). }
  assert (Htlb_final : hart_tlb h_final = tlb').
  { unfold h_final, retired, h_write, h_read, retire_to, set_sbuf, set_pc, set_csr, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Htlb_final. apply scalar_ram_load_clock_preserves_direct_cache.
    apply (scalar_direct_cache_lookup_frame tlb' fetched); [|exact Hfetched_cache].
    rewrite Hbefore_write_other by discriminate.
    unfold initial, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin. unfold final, body.
    rewrite (scalar_board_controls_through_clock _ r Hin),
      (scalar_board_controls_through_xwrite _ _ _ r Hin).
    unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hbefore_write_lookup; reflexivity || discriminate. }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr h_final) final).
  { unfold h_final, retired, h_write, retire_to. cbn [set_sbuf set_pc set_csr hart_csr].
    rewrite MisaPreservation.write_xreg_preserves_csr.
    eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
      [reflexivity|reflexivity| |].
    - unfold final, body, sail_mip_raw, r_mip.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia).
      rewrite Hbefore_write_other by discriminate.
      unfold initial, put_sail_nextpc.
      rewrite register_lookup_set_other, Hframe by (reflexivity || discriminate).
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final h_final final).
  { exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s
      h_final final ram trace Hschedule Hmacro eq_refl Hrelated_final Hdevices_final Hfinal_cache
      Hfinal_controls Hfinal_mip). }
  assert (Hclocked : scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final).
  { exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hexecution Hfinal_controls). }
  assert (Hreserve_final : ST.register_lookup sail_reservation_addr_reg final =
    ST.register_lookup sail_reservation_addr_reg s).
  { unfold final, body.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite sail_xwrite_lookup_other by (intros; reflexivity).
    apply Hbefore_write_lookup; reflexivity || discriminate. }
  eexists _, _, final. refine (conj Hclocked _). split.
  - apply R_wfi_boundary_active. exact Hwait_write.
  - unfold R_sail_reservation in *. rewrite Hreserve_final, Hreservation.
    unfold h_final, retired, h_write, h_read, retire_to, set_sbuf, set_pc, set_csr, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity.
Qed.

Theorem scalar_sail_board_clocked_rvc_control_from_fetch `{FloatOps} ram_size sys h s step_no
    (source_insn : Instr) (sail_insn : ST.instruction)
    (half : word16) (next_pc : word64) tlb' ic txns :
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
  let h_read := set_icache (set_tlb h tlb') ic in
  let retired := retire_to h_read next_pc in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 2 (zext32 half) (Some source_insn) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_RVC half) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  (forall sampled fetched body td tf te,
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) ->
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
    sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) td ->
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_RVC half) (fetched, mem) tf ->
    sail_run handle (Sail.execute sail_insn)
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2), mem)
      Sail.RETIRE_SUCCESS (body, mem) te ->
    exists info tr, sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem) (ST.Step_Execute (Sail.RETIRE_SUCCESS, info)) (body, mem) tr) ->
  (forall initial,
    R_hart h_read initial ->
    sail_nextpc initial = bv_add_Z (hart_pc h) 2 ->
    ST.register_lookup sail_r_misa initial = ST.register_lookup sail_r_misa s ->
    bv_bit (hart_pc h) 0 = false ->
    exists body trace,
      sail_run (with_registers reject_effects) (Sail.execute sail_insn)
        initial Sail.RETIRE_SUCCESS body trace /\
      R_hart h_read body /\
      sail_nextpc body = next_pc /\
      (forall r, r <> sail_nextpc_reg -> ST.register_lookup r body = ST.register_lookup r initial)) ->
  (fetch_instr_direct cfg h txns (FetchOk 2 (zext32 half) (Some source_insn) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired) ->
  Forall scalar_ram_load_store_success txns ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv h_read retired h_final
    sys_final Hprofile Hwait Hnone Hfetch Hactive Hexecute Hsource Htrace.
  exact (scalar_sail_board_clocked_rvc_control_with_link_from_fetch ram_size sys h s step_no
    source_insn sail_insn half rvc_x0 next_pc tlb' ic txns
    Hprofile Hwait Hnone Hfetch Hactive Hexecute Hsource Htrace).
Qed.
