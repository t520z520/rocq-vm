(** * Ordinary FENCE and FENCE.TSO retirement on the Sail board *)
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
  ScalarAccessFetchDataFrame ScalarAccessCounterGates ScalarAccessBoardIntWrite ScalarAccessBoardBareFetch PrivEquiv_MretSretMacro
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import LrScEquiv WfiBoundary.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_fence_rw_word : word32 := Z_to_bv 32 0x0330000f.

Definition scalar_fence_rw_source : Instr :=
  I_Fence (Z_to_bv 4 0) (Z_to_bv 4 3) (Z_to_bv 4 3).

Definition scalar_fence_rw_sail : ST.instruction :=
  ST.FENCE (Z_to_bv 4 0, Z_to_bv 4 3, Z_to_bv 4 3, Sail.zreg, Sail.zreg).

Lemma scalar_fence_rw_decode_source : decode32 scalar_fence_rw_word = Some scalar_fence_rw_source.
Proof.
  vm_compute. repeat first [reflexivity | solve [apply bv_eq; reflexivity] | progress f_equal].
Qed.

Lemma scalar_fence_rw_decode_sail : Sail.ext_decode scalar_fence_rw_word = ST.returnM scalar_fence_rw_sail.
Proof.
  vm_compute. repeat first [reflexivity | solve [apply bv_eq; reflexivity] | progress f_equal].
Qed.

Local Lemma scalar_fence_run_embeds board mem A (m : ST.M A) s answer s' trace :
  sail_run read_barrier_handler m s answer s' trace ->
  sail_run (sail_scalar_physical_effects board) m (s, mem) answer (s', mem) trace.
Proof.
  apply (sail_run_embed read_barrier_handler
    (sail_scalar_physical_effects board) (fun state => (state, mem))).
  intros T effect state result state' Hrun. destruct effect;
    cbn [read_barrier_handler reject_effects] in Hrun; try discriminate;
    inversion Hrun; subst; reflexivity.
Qed.

Local Lemma scalar_fence_rw_barrier_program fiom :
  fence_barrier_program
    (subrange_vec_dec (Sail.effective_fence_set (Z_to_bv 4 3) fiom) 1 0)
    (subrange_vec_dec (Sail.effective_fence_set (Z_to_bv 4 3) fiom) 1 0) =
  ST.Defs.sail_barrier ST.Barrier_RISCV_rw_rw.
Proof. destruct fiom; vm_compute; reflexivity. Qed.

(** The generated FIOM reads cannot change either side of the canonical
    rw,rw mask. The same trace has the actual read/write fence event. *)
Lemma sail_scalar_execute_fence_rw board s mem :
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.execute scalar_fence_rw_sail) (s, mem) Sail.RETIRE_SUCCESS (s, mem) trace /\
    In (SI.IEvent (SI.Barrier ST.Barrier_RISCV_rw_rw) tt) trace.
Proof.
  destruct (sail_is_fiom_active_runs s) as (ti & fiom & Hi).
  destruct (sail_generate_event_runs s ST.EV_FENCE) as (tg & Hg).
  set (event := (SI.IEvent (SI.Barrier ST.Barrier_RISCV_rw_rw) tt :
    SI.iEvent (fun _ => ST.exception))).
  assert (Hb : sail_run read_barrier_handler
    (ST.Defs.sail_barrier ST.Barrier_RISCV_rw_rw) s tt s [event]).
  { unfold ST.Defs.sail_barrier, event. econstructor; [reflexivity | constructor]. }
  exists (ti ++ (([event] ++ tg) ++ [])).
  split; [|apply in_or_app; right; simpl; auto].
  apply scalar_fence_run_embeds.
  change (Sail.execute scalar_fence_rw_sail) with
    (Sail.execute_FENCE (Z_to_bv 4 0) (Z_to_bv 4 3) (Z_to_bv 4 3) Sail.zreg Sail.zreg).
  unfold Sail.execute_FENCE.
  eapply sail_run_bind; [exact Hi |]. cbn beta iota zeta.
  change (sail_run read_barrier_handler
    (ST.Defs.bind0
      (ST.Defs.bind0
        (fence_barrier_program
          (subrange_vec_dec (Sail.effective_fence_set (Z_to_bv 4 3) fiom) 1 0)
          (subrange_vec_dec (Sail.effective_fence_set (Z_to_bv 4 3) fiom) 1 0))
        (Sail.generate_event ST.EV_FENCE))
      (ST.returnM Sail.RETIRE_SUCCESS))
    s Sail.RETIRE_SUCCESS s (([event] ++ tg) ++ [])).
  rewrite scalar_fence_rw_barrier_program.
  eapply sail_run_bind; [eapply sail_run_bind; [exact Hb | exact Hg] | constructor].
Qed.

(** The source retains its fetch-populated instruction cache and the direct
    TLB result. The ordinary fence itself changes no register or memory. *)
Theorem scalar_sail_board_fence_macro_from_fetch `{FloatOps}
    (word : word32) (sail_insn : ST.instruction) (fm pred succ : bv 4)
    (decode_sail : Sail.ext_decode word = ST.returnM sail_insn)
    (execute_fence : forall board s mem, exists trace,
      sail_run (sail_scalar_physical_effects board) (Sail.execute sail_insn)
        (s, mem) Sail.RETIRE_SUCCESS (s, mem) trace)
    ram_size sys h s step_no tlb' ic txns :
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
  let retired := retire_to h_read (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 word (Some (I_Fence fm pred succ)) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base word) (fetched, mem) trace /\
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
    R_wfi_boundary h_final final /\
    (R_sail_reservation (hart_reservation h) s ->
      R_sail_reservation (hart_reservation h_final) final).
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv h_read
    retired h_final sys_final Hboundary HS Hwait Hnone Hfetch_opcode Htrace_success Hcy Hir.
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
    as (Hsource_fetch & Hbus & fetched & tf & Hfetch & Hfetched_cache & Hframe).
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  set (final := tick_clock_state (successful_try_step_state body)).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched body tlb' ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & Hnext & Hbody_frame).
  destruct (execute_fence board body mem) as (te & Hexecute).
  assert (Hdecode_misa : ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s).
  { now rewrite Hframe by discriminate. }
  assert (Hdecode : forall sd,
    ST.register_lookup sail_r_misa sd = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode word)
      sd sail_insn sd trace).
  { intros sd _. rewrite decode_sail. eexists. constructor. }
  destruct (scalar_sail_base_write_active board mem s sampled fetched body step_no
    word sail_insn td tf te Hdecode Hdecode_misa Hlanding Hdispatch
    Hfetch Hexecute) as (info & tb & Hactive_run).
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
    - apply LabeledBoundaryBus. eapply StepUsing_Fence.
      + exact Hwait.
      + exact Hnone.
      + exact Hsource_fetch.
      + right. exact Hbuffer.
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
  assert (Hdevices_final : R_sail_board_devices sys_final final).
  { apply (scalar_successful_postlude_ticks_board_devices sys).
    eapply scalar_fetch_data_preserves_board_devices with (s := s) (fetched := fetched);
      [exact Hframe | intros; reflexivity | exact Hdev]. }
  assert (Htlb_final : hart_tlb h_final = tlb') by reflexivity.
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Htlb_final. apply scalar_ram_store_clock_preserves_direct_cache.
    apply (scalar_direct_cache_lookup_frame tlb' fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin. unfold final. rewrite (scalar_board_controls_through_clock _ r Hin).
    eapply scalar_board_controls_through_translation; [exact Hframe | intros; reflexivity | exact Hin]. }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr h_final) final).
  { unfold h_final, retired, h_read, retire_to. cbn [set_sbuf set_pc set_csr hart_csr].
    eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
      [reflexivity|reflexivity| |].
    - unfold final, sail_mip_raw, r_mip, body, put_sail_nextpc.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite register_lookup_set_other, Hframe by (reflexivity || discriminate).
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final h_final final).
  { exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s
      h_final final ram trace Hschedule Hmacro eq_refl Hrelated_final Hdevices_final Hfinal_cache
      Hfinal_controls Hfinal_mip). }
  exists final, trace. split; [exact Hmain|]. split; [exact Hmacro|]. split; [exact Houtcome|].
  split; [exact Hexecution|]. split.
  - apply (scalar_macro_execution_boundary _ _ _ _ _ _ _ _ Hexecution).
    constructor; assumption.
  - split; [exact Hfinal_controls|]. split.
    + apply R_wfi_boundary_active. exact Hwait.
    + unfold R_sail_reservation. intro Hreservation.
      change (hart_reservation h_final) with (hart_reservation h).
      unfold final, body, put_sail_nextpc.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other,
        register_lookup_set_other, Hframe by (reflexivity || discriminate).
      unfold sampled, s_irq.
      rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
        by reflexivity. exact Hreservation.
Qed.

(** In Bare mode the two successful source fetch transactions and the
    generated 32-bit fetch are obtained from the supplied RAM image. *)
Theorem scalar_sail_board_bare_fence_macro `{FloatOps}
    (word : word32) (sail_insn : ST.instruction) (fm pred succ : bv 4)
    (low_word : bv_extract 0 2 word = Z_to_bv 2 3)
    (decode_source : decode32 word = Some (I_Fence fm pred succ))
    (decode_sail : Sail.ext_decode word = ST.returnM sail_insn)
    (execute_fence : forall board s mem, exists trace,
      sail_run (sail_scalar_physical_effects board) (Sail.execute sail_insn)
        (s, mem) Sail.RETIRE_SUCCESS (s, mem) trace)
    ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let txns := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (hi, W2)] in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pc (ram_half ram pc))
    hi (ram_half ram hi) in
  let h_read := set_icache (set_tlb h (hart_tlb h)) ic in
  let h_final := set_sbuf (retire_to h_read (bv_add_Z pc 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  4 <= ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  translation_active (hart_csr h) (hart_priv h) = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  ram_word32 ram pc = word ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp (hart_csr h)) (hart_priv h) pc W4 AccFetch = true ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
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
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime rom ram pc hi txns s_irq handle mem bus ic h_read h_final
    sys_final Hsize Hboundary HS Hwait Hnone Hprofile Hsatp Hbare Halign Hraw Hrange Hpmp
    Hlegal Hcycle Hretire.
  assert (Hfetch_low : bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3).
  { now rewrite Hraw. }
  assert (Hfetch_op : forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 word (Some (I_Fence fm pred succ)) (hart_tlb h) ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched tr,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base word) (fetched, mem) tr /\
      R_scalar_direct_translation_cache (hart_tlb h) fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)).
  { intros sampled Hsample Hcache Hcontrols.
    destruct (scalar_sail_board_bare_fetch32 ram_size 0 h sampled rom ram
      ltac:(lia) Hsample
      (scalar_paging_registers_from_hart h sampled (hart_priv h) Hsample Hprofile Hsatp)
      Hbare Halign Hfetch_low Hrange Hpmp Hlegal
      (scalar_board_sv39_pma sampled Hcontrols) (scalar_board_sv39_htif sampled Hcontrols))
      as (Hsource_fetch & Hbus & tf & Hfetch).
    change (fetch_instr_direct cfg h txns (FetchOk 4 (ram_word32 ram pc)
      (decode32 (ram_word32 ram pc)) (hart_tlb h) ic)) in Hsource_fetch.
    change (sail_run handle (Sail.fetch tt) (sampled, mem)
      (ST.F_Base (ram_word32 ram pc)) (sampled, mem) tf) in Hfetch.
    rewrite Hraw, decode_source in Hsource_fetch. rewrite Hraw in Hfetch.
    split; [exact Hsource_fetch |]. split; [exact Hbus |].
    exists sampled, tf. split; [exact Hfetch |]. split; [exact Hcache |].
    intros; reflexivity. }
  assert (Htrace : Forall scalar_ram_load_store_success txns).
  { unfold txns. repeat first [apply scalar_ram_read_txn_success | constructor]. }
  destruct (scalar_sail_board_fence_macro_from_fetch word sail_insn fm pred succ
    decode_sail execute_fence ram_size sys h s step_no
    (hart_tlb h) ic txns Hboundary HS Hwait Hnone Hfetch_op Htrace Hcycle Hretire)
    as (final & trace & Hmain & Hmacro & Houtcome & Hexec & Hboundary_final & _).
  exists final, trace. exact (conj Hmain (conj Hmacro (conj Houtcome (conj Hexec Hboundary_final)))).
Qed.

Local Lemma scalar_execute_fence_rw board s mem :
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.execute scalar_fence_rw_sail) (s, mem) Sail.RETIRE_SUCCESS (s, mem) trace.
Proof. destruct (sail_scalar_execute_fence_rw board s mem) as (tr & Hrun & _). now exists tr. Qed.

Definition scalar_sail_board_fence_rw_macro_from_fetch `{FloatOps} :=
  scalar_sail_board_fence_macro_from_fetch scalar_fence_rw_word scalar_fence_rw_sail
    (Z_to_bv 4 0) (Z_to_bv 4 3) (Z_to_bv 4 3) scalar_fence_rw_decode_sail scalar_execute_fence_rw.

Definition scalar_sail_board_bare_fence_rw_macro `{FloatOps} :=
  scalar_sail_board_bare_fence_macro scalar_fence_rw_word scalar_fence_rw_sail
    (Z_to_bv 4 0) (Z_to_bv 4 3) (Z_to_bv 4 3)
    ltac:(apply bv_eq; vm_compute; reflexivity) scalar_fence_rw_decode_source scalar_fence_rw_decode_sail scalar_execute_fence_rw.

Definition scalar_fence_tso_word : word32 := Z_to_bv 32 0x8330000f.

Lemma scalar_fence_tso_decode_source :
  decode32 scalar_fence_tso_word = Some (I_Fence (Z_to_bv 4 8) (Z_to_bv 4 3) (Z_to_bv 4 3)).
Proof.
  vm_compute. repeat first [reflexivity | solve [apply bv_eq; reflexivity] | progress f_equal].
Qed.

Lemma scalar_fence_tso_decode_sail :
  Sail.ext_decode scalar_fence_tso_word = ST.returnM (ST.FENCE_TSO tt).
Proof. vm_compute. reflexivity. Qed.

Lemma sail_scalar_execute_fence_tso board s mem :
  sail_run (sail_scalar_physical_effects board)
    (Sail.execute (ST.FENCE_TSO tt)) (s, mem) Sail.RETIRE_SUCCESS (s, mem)
    [SI.IEvent (SI.Barrier ST.Barrier_RISCV_tso) tt].
Proof.
  change (Sail.execute (ST.FENCE_TSO tt)) with (Sail.execute_FENCE_TSO tt).
  unfold Sail.execute_FENCE_TSO, ST.Defs.sail_barrier.
  econstructor; [reflexivity|constructor].
Qed.

Local Lemma scalar_execute_fence_tso board s mem :
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (ST.FENCE_TSO tt)) (s, mem) Sail.RETIRE_SUCCESS (s, mem) trace.
Proof. eexists. apply sail_scalar_execute_fence_tso. Qed.

Definition scalar_sail_board_fence_tso_macro_from_fetch `{FloatOps} :=
  scalar_sail_board_fence_macro_from_fetch scalar_fence_tso_word (ST.FENCE_TSO tt)
    (Z_to_bv 4 8) (Z_to_bv 4 3) (Z_to_bv 4 3) scalar_fence_tso_decode_sail scalar_execute_fence_tso.

Definition scalar_sail_board_bare_fence_tso_macro `{FloatOps} :=
  scalar_sail_board_bare_fence_macro scalar_fence_tso_word (ST.FENCE_TSO tt)
    (Z_to_bv 4 8) (Z_to_bv 4 3) (Z_to_bv 4 3)
    ltac:(apply bv_eq; vm_compute; reflexivity) scalar_fence_tso_decode_source scalar_fence_tso_decode_sail scalar_execute_fence_tso.
