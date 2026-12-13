(** * Bare LR.D retirement after a matched instruction fetch *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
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
  LrScEquiv ScalarAccessBoardLrCheckedRead ScalarAccessBoardLrReservationState
  ScalarAccessBoardRamPma ScalarAccessBoardAmoSourceRoute.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_sail_board_lrsc_w8_pma ram_size pa (store : bool) :
  0 < ram_size <= 0x80000000 ->
  range_contains 0x80000000 ram_size pa W8 = true ->
  pma_check_access (board_to_platform_cfg (sail_rva20s64_board_config ram_size) 0)
    pa W8 (if store then AccStore else AccLoad) true false = Some pma_ram_attrs.
Proof.
  intros Hsize Hrange.
  unfold range_contains in Hrange.
  apply bool_decide_eq_true_1 in Hrange as [Hlo Hhi].
  change (bv_unsigned pa + 8 <= 0x80000000 + ram_size) in Hhi.
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). lia. }
  unfold pma_check_access, pma_check_range. rewrite Hvalid.
  rewrite scalar_sail_board_ram_pma_lookup by (assumption || reflexivity).
  destruct store; reflexivity.
Qed.

Theorem scalar_sail_board_atomic_macro_from_fetch_and_data_translation `{FloatOps} ram_size sys h s step_no
    (raw : word32) (source_insn : Instr) (sail_insn : ST.instruction) rd
    (value : word64) (reservation : option paddr) tlb' tlb_data ic fetch_bus data_bus (ram_final : RamState) :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let mem_final := mkSailPhysicalMemory rom ram_final in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let txns := fetch_bus ++ data_bus in
  let h_fetch := set_icache (set_tlb h tlb') ic in
  let h_read := set_icache (set_tlb h tlb_data) ic in
  let h_reserved := set_reservation h_read reservation in
  let h_write := write_xreg h_reserved rd value in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram_final) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus fetch_bus ram ram /\
    exists fetched trace decode_trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace) ->
  (forall body, R_hart h_fetch body -> scalar_board_controls_preserved s body ->
    R_scalar_direct_translation_cache tlb' body ->
    ST.register_lookup sail_reservation_addr_reg body = ST.register_lookup sail_reservation_addr_reg s ->
    exists translated trace,
      R_scalar_direct_translation_cache tlb_data translated /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body) /\
      sail_run handle (Sail.execute sail_insn)
        (body, mem) Sail.RETIRE_SUCCESS
        (sail_xwrite (scalar_sail_set_reservation translated reservation) rd value, mem_final) trace) ->
  (fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (Some source_insn) tlb' ic) ->
    hart_sbuf h = [] ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired) ->
  bus_txns_step bus data_bus ram ram_final ->
  Forall (fun t : BusTxn => exists result, snd t = BusOk result) txns ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram_final /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem_final trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final /\
    R_sail_reservation (hart_reservation h_final) final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem mem_final bus cs priv
    txns h_fetch h_read h_reserved h_write retired h_final sys_final
    Hsize Hboundary HS Hwait Hnone
    Hfetch_opcode Hexecution_body Hsource Hdata_bus Htrace_success Hcy Hir.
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
    (scalar_board_sv39_controls_frame s sampled Hsample_frame Hcontrols) Hsample_misa)
    as (Hsource_fetch & Hfetch_bus & fetched & tf & tdecode & Hfetch & Hfetched_cache & Hframe & Hdecode_regs).
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched body tlb' ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & _ & _).
  pose proof (scalar_board_controls_through_translation s fetched body
    Hframe ltac:(intros; reflexivity)) as Hbody_controls.
  assert (Hbody_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r body = ST.register_lookup r s).
  { intros r Htlb Hnextpc Hinc Hreg.
    unfold body, put_sail_nextpc.
    rewrite register_lookup_set_other, Hframe by assumption.
    unfold sampled. rewrite sample_retirement_lookup_other by exact Hinc.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hbody_cache : R_scalar_direct_translation_cache tlb' body).
  { apply (scalar_direct_cache_lookup_frame tlb' fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  destruct (Hexecution_body body Hbody Hbody_controls Hbody_cache
    (Hbody_lookup sail_reservation_addr_reg ltac:(discriminate) eq_refl eq_refl eq_refl))
    as (translated & te & Htranslated_cache & Htranslated_frame & Hexec).
  set (reserved := scalar_sail_set_reservation translated reservation).
  set (body_out := sail_xwrite reserved rd value).
  set (final := tick_clock_state (successful_try_step_state body_out)).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched translated tlb_data ic
    Hirq_rel Hframe Htranslated_frame) as (_ & _ & Htranslated & Hnext & Hdata_frame).
  assert (Hdata_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r translated = ST.register_lookup r s).
  { intros r Htlb Hnpc Hinc Hmip_reg.
    rewrite Htranslated_frame by exact Htlb. now apply Hbody_lookup. }
  pose proof (scalar_R_hart_set_reservation h_read translated reservation Htranslated)
    as Hrelated_reserved.
  pose proof (R_hart_write_xreg h_reserved reserved rd value Hrelated_reserved) as Hwrite.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hdecode_regs) as Hdecode.
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_base handle
    ltac:(intros T e [regs memory]; reflexivity) ltac:(intros; reflexivity)
    ltac:(intros; reflexivity)
    sampled mem fetched mem fetched mem body_out mem_final step_no raw sail_insn
    false td [] tf tdecode te (outcome := Sail.RETIRE_SUCCESS)
    Hdispatch Hreenter Hfetch Hdecode Hlanding I Hexec) as (tb & Hactive_run).
  set (info := active_base_instruction_info sampled raw sail_insn false) in *.
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg body_out = ST.HART_ACTIVE tt).
  { apply (R_hart_active h_write body_out Hwrite).
    unfold h_write, h_reserved, h_read, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hwait. }
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hactive_irq.
  pose proof (R_hart_no_trigger_index h_write body_out Hwrite) as Htrigger.
  destruct (sail_scalar_macro_retired_from_active board step_no false s mem s_irq body_out mem_final
    info ti tb Hirq Hactive_irq Hactive_run Hactive_body Htrigger) as (trace & Hmacro).
  assert (Houtcome : sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired).
  { eapply sail_scalar_macro_observes_active; try eassumption.
    rewrite (R_hart_active h s Hrel Hwait). reflexivity. }
  destruct (scalar_counter_gates_after_fetch_data cs s_irq translated
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcy Hir Hdata_frame) as [Hcycle_body Hretire_body].
  assert (Hcycle : clock_gate body_out (ST.register_lookup sail_priv_reg body_out) =
      negb (bv_bit (csr_mcountinhibit cs) 0)).
  { unfold body_out, clock_gate. fold sail_mcountinhibit_reg.
    rewrite (sail_xwrite_lookup_other_number reserved rd value ST.mcyclecfg) by
      (cbn [ST.num_of_register_bitvector_64]; lia).
    rewrite (sail_xwrite_lookup_other_bucket reserved rd value sail_priv_reg) by
      (intros; discriminate).
    rewrite (sail_xwrite_lookup_other_bucket reserved rd value sail_mcountinhibit_reg) by
      (intros; discriminate).
    unfold reserved. rewrite !scalar_sail_reservation_lookup_other by discriminate.
    exact Hcycle_body. }
  assert (Hretire : ST.register_lookup sail_minstret_increment_reg body_out =
      negb (bv_bit (csr_mcountinhibit cs) 2)).
  { unfold body_out. rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate).
    unfold reserved. rewrite scalar_sail_reservation_lookup_other by discriminate.
    exact Hretire_body. }
  assert (Hcsr : hart_csr h_write = cs).
  { unfold h_write. rewrite MisaPreservation.write_xreg_preserves_csr. reflexivity. }
  rewrite <- Hcsr in Hcycle, Hretire.
  pose proof (scalar_retire_to_hart_agrees h_write body_out Hwrite Hcycle Hretire Htrigger) as Hfinal.
  change (R_hart (retire_to h_write (sail_nextpc body_out)) final) in Hfinal.
  unfold body_out at 1 in Hfinal. rewrite xwrite_preserves_sail_nextpc in Hfinal.
  assert (Hnext_reserved : sail_nextpc reserved = sail_nextpc translated).
  { unfold reserved, sail_nextpc. now rewrite scalar_sail_reservation_lookup_other by discriminate. }
  rewrite Hnext_reserved, Hnext in Hfinal. change (R_hart retired final) in Hfinal.
  assert (Hbus : bus_txns_step bus txns ram ram_final).
  { eapply bus_txns_step_append; eassumption. }
  assert (Hretired_empty : hart_sbuf retired = []).
  { exact (R_hart_sbuf_nil _ _ Hfinal). }
  assert (Hmain : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation HRetired txns) h_final ram_final).
  { replace txns with (txns ++ map drain_txn (hart_sbuf retired))
      by now rewrite Hretired_empty, app_nil_r.
    eapply LabeledMacro with (event := HBus txns) (h1 := retired) (b1 := ram_final).
    - exact Hbuffer.
    - apply LabeledBoundaryBus. exact (Hsource Hsource_fetch Hbuffer).
    - exact Hbus.
    - rewrite Hretired_empty. constructor. }
  assert (Hrelated_final : R_hart h_final final).
  { unfold h_final. rewrite (set_sbuf_nil_of_empty _ Hretired_empty). exact Hfinal. }
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys_final).
  { unfold sys_final, h_final.
    rewrite (set_sbuf_nil_of_empty _ Hretired_empty).
    eapply rt_trans with (y := scalar_source_board retired sys ram_final).
    - apply rt_step. eapply scalar_sail_board_successful_ram_hart0_step; try eassumption.
      change (hart_step_direct cfg irqs mtime h (HBus txns) retired).
      exact (hart_step_outcome_erase _ _ _ _ _ _ _ (Hsource Hsource_fetch Hbuffer)).
    - apply rt_step. apply Sys_ClintTick. }
  assert (Hdevices_final : R_sail_board_devices sys_final final).
  { unfold final, body_out. apply (scalar_successful_postlude_ticks_board_devices sys).
    apply scalar_ram_load_wb_preserves_board_devices.
    unfold reserved.
    destruct Hdev as [[Hmsip Hcmp Htime] Hsignals]. constructor.
    - constructor; rewrite scalar_sail_reservation_lookup_other, Hdata_lookup by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !scalar_sail_reservation_lookup_other, !Hdata_lookup by (reflexivity || discriminate). }
  assert (Htlb_final : hart_tlb h_final = tlb_data).
  { unfold h_final, retired, h_write, h_read, retire_to, set_sbuf, set_pc, set_csr, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Htlb_final. unfold final, body_out. apply scalar_ram_load_clock_preserves_direct_cache.
    apply (scalar_direct_cache_lookup_frame tlb_data translated); [|exact Htranslated_cache].
    unfold reserved. now rewrite scalar_sail_reservation_lookup_other by discriminate. }
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin. unfold final, body_out.
    rewrite (scalar_board_controls_through_clock _ r Hin),
      (scalar_board_controls_through_xwrite _ _ _ r Hin).
    unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      unfold reserved; rewrite scalar_sail_reservation_lookup_other by discriminate;
      apply Hdata_lookup; reflexivity || discriminate. }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr h_final) final).
  { unfold h_final, retired, h_write, retire_to. cbn [set_sbuf set_pc set_csr hart_csr].
    rewrite MisaPreservation.write_xreg_preserves_csr.
    eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
      [reflexivity|reflexivity| |].
    - unfold final, body_out, sail_mip_raw, r_mip, reserved.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia).
      rewrite scalar_sail_reservation_lookup_other, Htranslated_frame by discriminate.
      unfold body, put_sail_nextpc.
      rewrite register_lookup_set_other, Hframe by (reflexivity || discriminate).
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final h_final final).
  { exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s
      h_final final ram_final trace Hschedule Hmacro eq_refl Hrelated_final Hdevices_final Hfinal_cache
      Hfinal_controls Hfinal_mip). }
  exists final, trace. split; [exact Hmain|]. split; [exact Hmacro|]. split; [exact Houtcome|].
  split; [exact Hexecution|]. split.
  - apply (scalar_macro_execution_boundary _ _ _ _ _ _ _ _ Hexecution).
    constructor; assumption.
  - assert (Hinstalled : hart_reservation h_final = reservation).
    { unfold h_final, retired, h_write, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
    unfold R_sail_reservation, final, body_out.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate).
    unfold reserved, scalar_sail_set_reservation. rewrite register_lookup_set_same.
    now rewrite Hinstalled.
Qed.

Theorem scalar_sail_board_atomic_macro_from_fetch `{FloatOps} ram_size sys h s step_no
    (raw : word32) (source_insn : Instr) (sail_insn : ST.instruction) rd
    (value : word64) (reservation : option paddr) tlb' ic fetch_bus data_bus (ram_final : RamState) :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let mem_final := mkSailPhysicalMemory rom ram_final in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let txns := fetch_bus ++ data_bus in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_reserved := set_reservation h_read reservation in
  let h_write := write_xreg h_reserved rd value in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram_final) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus fetch_bus ram ram /\
    exists fetched trace decode_trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace) ->
  (forall body, R_hart h_read body -> scalar_board_controls_preserved s body ->
    R_scalar_direct_translation_cache tlb' body ->
    ST.register_lookup sail_reservation_addr_reg body = ST.register_lookup sail_reservation_addr_reg s ->
    exists trace, sail_run handle (Sail.execute sail_insn)
      (body, mem) Sail.RETIRE_SUCCESS
      (sail_xwrite (scalar_sail_set_reservation body reservation) rd value, mem_final) trace) ->
  (fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (Some source_insn) tlb' ic) ->
    hart_sbuf h = [] ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired) ->
  bus_txns_step bus data_bus ram ram_final ->
  Forall scalar_ram_load_store_success txns ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram_final /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem_final trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final /\
    R_sail_reservation (hart_reservation h_final) final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem mem_final bus cs priv
    txns h_read h_reserved h_write retired h_final sys_final
    Hsize Hboundary HS Hwait Hnone Hfetch Hbody Hsource Hbus Htrace Hcy Hir.
  eapply (scalar_sail_board_atomic_macro_from_fetch_and_data_translation
     ram_size sys h s step_no raw source_insn sail_insn rd value reservation tlb' tlb' ic
     fetch_bus data_bus ram_final Hsize Hboundary HS Hwait Hnone Hfetch);
    [|exact Hsource|exact Hbus| |exact Hcy|exact Hir].
  - intros body Hrelated Hcontrols Hcache Hres.
    destruct (Hbody body Hrelated Hcontrols Hcache Hres) as [trace Hrun].
    exists body, trace. split; [exact Hcache|]. split; [intros; reflexivity|exact Hrun].
  - eapply Forall_impl; [|exact Htrace]. intros t Ht. exact (proj2 Ht).
Qed.

Theorem scalar_sail_board_lr_w8_macro_from_fetch `{FloatOps} ram_size sys h s step_no
    (raw : word32) (aq rl : bool) rd rs1 tlb' ic fetch_bus :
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
  let source_insn := I_LR AW8 aq rl rd rs1 in
  let sail_insn := ST.LOADRES (aq, rl, ST.Regidx rs1, 8, ST.Regidx rd) in
  let pa := read_xreg h rs1 in
  let value := scalar_sail_lr_ram_read_value ram pa in
  let transaction := (BusLoad pa W8 RData, BusOk value) in
  let txns := fetch_bus ++ [transaction] in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_reserved := set_reservation h_read (Some pa) in
  let h_write := write_xreg h_reserved rd value in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  translation_active cs (effective_priv cs priv AccLoad) = false ->
  is_aligned pa W8 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W8 = true ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa W8 AccLoad = true ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus fetch_bus ram ram /\
    exists fetched trace decode_trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace) ->
  (forall body, R_hart h_read body -> scalar_board_controls_preserved s body ->
    exists trace, sail_run handle (Sail.execute sail_insn)
      (body, mem) Sail.RETIRE_SUCCESS
      (sail_xwrite (scalar_sail_set_reservation body (Some pa)) rd value, mem) trace) ->
  Forall scalar_ram_load_store_success fetch_bus ->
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
    R_sail_reservation (hart_reservation h_final) final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv source_insn sail_insn
    pa value transaction txns h_read h_reserved h_write retired h_final sys_final
    Hsize Hboundary HS Hwait Hnone Hbare Halign Hrange Hpmp
    Hfetch Hexec Hsuccess Hcy Hir.
  pose proof (scalar_sail_board_lrsc_w8_pma ram_size pa false Hsize Hrange) as Hpma.
  eapply (scalar_sail_board_atomic_macro_from_fetch ram_size sys h s step_no
    raw source_insn sail_insn rd value (Some pa) tlb' ic fetch_bus [transaction] ram
    Hsize Hboundary HS Hwait Hnone Hfetch (fun body Hb Hc _ _ => Hexec body Hb Hc)); [| | |exact Hcy|exact Hir].
  - intros Hsource_fetch Hbuffer.
    replace (fetch_bus ++ [transaction]) with (fetch_bus ++ [] ++ [transaction]) by reflexivity.
    exact (@StepUsing_LR H translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h fetch_bus [] 4 raw tlb' ic
      AW8 aq rl rd rs1 pa tlb' pma_ram_attrs value Hwait Hnone Hsource_fetch Hbuffer
      Halign (TransDirect_Bare cfg cs tlb' priv AccLoad pa Hbare) Hpmp Hpma).
  - unfold transaction. econstructor; [|constructor].
    unfold value, scalar_sail_lr_ram_read_value. now apply Ram_Load.
  - apply Forall_app. split; [exact Hsuccess|].
    constructor; [split; [exact I|eexists; reflexivity]|constructor].
Qed.
