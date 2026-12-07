(** * Matched WFI fetch and wait entry at the exact PMA board boundary *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs SigEquiv SeqMacroOutcome BoundaryOutcomeAgreement
  HartStateEquiv MachineRegisterEquiv ClockBridge PCBridge FenceEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull IrqEquivSourceMipBridge SailIrqUpdate
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude ScalarAccessBoardControls
  ScalarAccessBoardSoftwareMip ScalarAccessUpdateMip ScalarAccessSampledNoIrq
  ScalarAccessActiveLoad ScalarAccessFetchDataFrame ScalarAccessPmaRangeComposition
  EcallEbreakEquiv PrivEquiv_MretSretMacro WfiEquiv WfiBoundary WfiEquiv_ActiveBody ActiveOpImm LrScEquiv
  ScalarAccessWfiEntryFromRuns ScalarAccessBoardWfiBoundary ScalarAccessBoardClockProfile
  ScalarAccessBoardClockMisaProfile ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan ICacheBoundary SailRunDeterminism.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_wfi_entry_from_matched_fetch_with_controls `{FloatOps}
    ram_size sys h s step_no tlb ic txns fetched tf :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let raw := wfi_base_word in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let h_body := set_icache (set_tlb h tlb) ic in
  let h' := enter_wfi cfg h_body 4 in
  let sys' := scalar_source_board_tick (scalar_source_board h' sys ram) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  or (hart_priv h = PrivM) (hart_priv h = PrivS) ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some I_WFI) tlb ic) ->
  bus_txns_step bus txns ram ram ->
  Forall scalar_ram_load_store_success txns ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) tf ->
  R_scalar_direct_translation_cache tlb fetched ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HWfiEntered txns) h' ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem true final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem true trace HWfiEntered /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    R_scalar_exact_board_boundary ram_size sys' h' final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime ram mem handle bus raw s_irq sampled h_body h' sys'
    Hboundary Hwait Hnone Hpriv Hsource_fetch Hbus Hsuccess Hfetch Hfetched_cache Hframe.
  pose proof (scalar_exact_board_boundary_misa sys h s ram_size Hboundary) as Hmisa_value.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware
    Hsaved Hreserve Hzero Hmisa Hid].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa_value; reflexivity).
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  set (info := active_base_instruction_info sampled raw (ST.WFI tt) false).
  set (final := tick_clock_state (sail_wfi_wait_state body info)).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched body tlb ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & Hnext & _).
  assert (Hreenter : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hdecode : sail_run handle (Sail.ext_decode raw)
    (fetched, mem) (ST.WFI tt) (fetched, mem) []).
  { unfold raw. rewrite WfiEquiv_ActiveBody.sail_decode_wfi_base_word. constructor. }
  assert (Hexec_regs : exists te, sail_run (with_registers reject_effects)
    (Sail.execute_WFI tt) body (ST.Enter_Wait ST.WAIT_WFI) body te).
  { pose proof (R_hart_privilege h_body body Hbody) as Hbody_priv.
    change (ST.register_lookup sail_priv_reg body = sail_privilege_of (hart_priv h)) in Hbody_priv.
    destruct Hpriv as [HM|HSup].
    - apply sail_execute_WFI_machine_runs.
      change (ST.register_lookup sail_priv_reg body = ST.Machine). now rewrite Hbody_priv, HM.
    - apply sail_execute_WFI_supervisor_runs.
      change (ST.register_lookup sail_priv_reg body = ST.Supervisor). now rewrite Hbody_priv, HSup. }
  destruct Hexec_regs as (te & Hexec_regs).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexec_regs) as Hexec.
  destruct (sail_run_hart_active_scalar_base handle
    ltac:(intros T e [regs memory]; reflexivity) ltac:(intros; reflexivity)
    ltac:(intros; reflexivity)
    sampled mem fetched mem fetched mem body mem step_no raw (ST.WFI tt) false td [] tf
    [] te (outcome := ST.Enter_Wait ST.WAIT_WFI)
    Hdispatch Hreenter Hfetch Hdecode Hlanding I Hexec) as (tb & Hactive).
  assert (Hbody_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r body = ST.register_lookup r s).
  { intros r Htlb Hnextpc Hinc Hreg. unfold body, put_sail_nextpc.
    rewrite register_lookup_set_other, Hframe by assumption.
    unfold sampled, s_irq. now rewrite sample_retirement_lookup_other,
      ScalarAccessUpdateMip.scalar_mip_update_lookup by assumption. }
  assert (Hfilter : Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) (sail_wfi_wait_state body info))
    (ST.register_lookup sail_priv_reg (sail_wfi_wait_state body info)) = ('b"0")).
  { unfold sail_wfi_wait_state. rewrite !register_lookup_set_other by reflexivity.
    rewrite !Hbody_lookup by (reflexivity || discriminate).
    exact (proj1 (scalar_board_clock_filter_bits_clear s (ST.register_lookup sail_priv_reg s) Hzero)). }
  destruct (scalar_sail_wfi_entry_macro_from_runs board step_no irqs mtime bus
    h ram ram txns 4 raw tlb ic s mem s_irq mem body mem info ti tb
    Hbuffer Hwait Hnone Hsource_fetch Hpriv eq_refl Hbus Hirq
    (R_hart_active _ _ Hrel Hwait) (R_hart_active _ _ Hirq_rel Hwait) Hactive Hbody Hfilter)
    as (trace & Hsource & Hrun & Houtcome & Hrelated).
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys').
  { exact (scalar_sail_board_source_macro_realizes_sys_steps ram_size
      (scalar_sail_board_ram_trace_routes ram_size) sys h h' (mkHartMacroObservation HWfiEntered txns) ram
      Hsingle Hhart0 (scalar_successful_ram_transactions_routable board txns ram ram Hsuccess Hbus) Hsource). }
  assert (Hdevices_final : R_sail_board_devices sys' final).
  { apply (scalar_wfi_entry_ticks_board_devices sys).
    destruct Hdev as [[Hmsip Hcmp Htime] Hsignals]. constructor.
    - constructor; rewrite Hbody_lookup by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !Hbody_lookup by (reflexivity || discriminate). }
  assert (Hcontrols_final : scalar_board_controls_preserved s final).
  { apply scalar_wfi_entry_controls_frame.
    intros r Hin. unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction; apply Hbody_lookup; reflexivity || discriminate. }
  assert (Hcache_final : R_scalar_direct_translation_cache (hart_tlb h') final).
  { change (R_scalar_direct_translation_cache tlb final).
    unfold final. apply scalar_wfi_entry_direct_cache_frame.
    apply scalar_direct_cache_lookup_frame with (s := fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hsoftware_final : scalar_mip_software_frame (hart_csr h') final).
  { change (scalar_mip_software_frame (bump_counters false (hart_csr h)) final).
    apply scalar_wfi_entry_software_mip_frame.
    eapply scalar_software_mip_frame_congr with (cs := hart_csr h) (s := s_irq);
      [reflexivity|reflexivity| |].
    - unfold sail_mip_raw, body, put_sail_nextpc.
      rewrite register_lookup_set_other, Hframe by (reflexivity || discriminate).
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  exists final, trace. split; [exact Hsource|]. split; [exact Hrun|].
  split; [exact Houtcome|]. split; [exact Hschedule|].
  split; [|exact Hcontrols_final].
  constructor; try assumption.
  - intros hid Hhid.
    change (<[0%nat := h']> (sys_harts sys) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle.
  - change (<[0%nat := h']> (sys_harts sys) !! 0%nat = Some h'). apply lookup_insert_eq.
  - eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hcontrols_final.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto.
  - apply R_wfi_boundary_entry; [reflexivity| |exact Hnext].
    unfold info, raw, active_base_instruction_info, wfi_base_word. reflexivity.
  - change (R_sail_reservation (hart_reservation h) final).
    unfold R_sail_reservation in *. unfold final, sail_wfi_wait_state.
    now rewrite tick_clock_lookup_other, register_lookup_set_other, Hbody_lookup by (reflexivity || discriminate).
  - exact (scalar_board_clock_filters_preserved s final Hcontrols_final Hzero).
  - exact (scalar_board_silent_schedule_preserves_misa board sys sys' Hschedule Hmisa).
  - unfold final, sail_wfi_wait_state.
    now rewrite tick_clock_lookup_other, register_lookup_set_other, Hbody_lookup by (reflexivity || discriminate).
Qed.

(** Reflect the actual sampled WFI fetch into its coherent source fetch and
    retain cache coherence at the waiting endpoint. *)
Theorem scalar_exact_board_wfi_entry_actual_sampled_fetch_with_controls `{FloatOps} sys h s step_no :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  (hart_priv h = PrivM \/ hart_priv h = PrivS) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  is_aligned (hart_pc h) W2 = true ->
  (exists fetched actual_trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (sampled, mem) (ST.F_Base wfi_base_word) (fetched, mem) actual_trace) ->
  exists txns tlb ic final trace,
    let h' := enter_wfi cfg (set_icache (set_tlb h tlb) ic) 4 in
    let sys' := scalar_source_board_tick (scalar_source_board h' sys ram) in
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation HWfiEntered txns) h' ram /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem true final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem true trace HWfiEntered /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    R_scalar_exact_board_boundary 0x80000000 sys' h' final /\
    icache_byte_matches_ram (sys_ram sys') (hart_icache h') /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg ram mem sampled Hboundary Hwait Hnone Hpriv Hpaging Hsatp Hlegal Hcoherent Haligned
    (actual_fetched & actual_trace & Hactual).
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hlegal Hcoherent Haligned)
    as (txns & source & result & final_tlb & fetched & canonical & Htrace & Hmatch).
  unfold scalar_exact_board_fetch_match in Hmatch.
  destruct Hmatch as (Hsource & Hbus & Hagree & Hcanonical & _ & Hfetched_cache & Hframe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcanonical Hactual)
    as (Hresult & Hregisters & Htrace_eq).
  pose proof (f_equal fst Hregisters) as Hfetched. cbn in Hfetched. subst fetched canonical.
  rewrite Hresult in Hagree. inversion Hagree; subst.
  assert (Hdecode : decode32 wfi_base_word = Some I_WFI) by (vm_compute; reflexivity).
  rewrite Hdecode in Hsource.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram txns 4
    wfi_base_word (Some I_WFI) final_tlb ic ram ltac:(lia) Hcoherent Hsource Hbus) as [Hicache _].
  destruct (scalar_exact_board_wfi_entry_from_matched_fetch_with_controls 0x80000000 sys h s step_no final_tlb ic txns
    actual_fetched actual_trace Hboundary Hwait Hnone Hpriv Hsource Hbus Htrace Hactual Hfetched_cache Hframe)
    as (final & trace & Hmain & Hrun & Houtcome & Hschedule & Hexact & Hcontrols).
  exists txns, final_tlb, ic, final, trace. split; [exact Hmain|]. split; [exact Hrun|].
  split; [exact Houtcome|]. split; [exact Hschedule|]. split; [exact Hexact|exact (conj Hicache Hcontrols)].
Qed.

Theorem scalar_exact_board_wfi_entry_from_matched_fetch `{FloatOps}
    ram_size sys h s step_no tlb ic txns fetched tf :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let raw := wfi_base_word in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let h_body := set_icache (set_tlb h tlb) ic in
  let h' := enter_wfi cfg h_body 4 in
  let sys' := scalar_source_board_tick (scalar_source_board h' sys ram) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  or (hart_priv h = PrivM) (hart_priv h = PrivS) ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some I_WFI) tlb ic) ->
  bus_txns_step bus txns ram ram ->
  Forall scalar_ram_load_store_success txns ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) tf ->
  R_scalar_direct_translation_cache tlb fetched ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HWfiEntered txns) h' ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem true final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem true trace HWfiEntered /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    R_scalar_exact_board_boundary ram_size sys' h' final.
Proof.
  intros board cfg irqs mtime ram mem handle bus raw s_irq sampled h_body h' sys'
    Hboundary Hwait Hnone Hpriv Hsource_fetch Hbus Hsuccess Hfetch Hfetched_cache Hframe.
  destruct (scalar_exact_board_wfi_entry_from_matched_fetch_with_controls ram_size sys h s step_no
    tlb ic txns fetched tf Hboundary Hwait Hnone Hpriv Hsource_fetch Hbus Hsuccess Hfetch Hfetched_cache Hframe)
    as (final & trace & Hmain & Hrun & Hobserve & Hschedule & Hexact & _).
  exists final, trace.
  exact (conj Hmain (conj Hrun (conj Hobserve (conj Hschedule Hexact)))).
Qed.

Theorem scalar_exact_board_wfi_entry_actual_sampled_fetch `{FloatOps} sys h s step_no :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  (hart_priv h = PrivM \/ hart_priv h = PrivS) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  is_aligned (hart_pc h) W2 = true ->
  (exists fetched actual_trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (sampled, mem) (ST.F_Base wfi_base_word) (fetched, mem) actual_trace) ->
  exists txns tlb ic final trace,
    let h' := enter_wfi cfg (set_icache (set_tlb h tlb) ic) 4 in
    let sys' := scalar_source_board_tick (scalar_source_board h' sys ram) in
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation HWfiEntered txns) h' ram /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem true final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem true trace HWfiEntered /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    R_scalar_exact_board_boundary 0x80000000 sys' h' final /\
    icache_byte_matches_ram (sys_ram sys') (hart_icache h').
Proof.
  intros board cfg ram mem sampled Hboundary Hwait Hnone Hpriv Hpaging Hsatp Hlegal Hcoherent Haligned Hfetch.
  destruct (scalar_exact_board_wfi_entry_actual_sampled_fetch_with_controls sys h s step_no Hboundary
    Hwait Hnone Hpriv Hpaging Hsatp Hlegal Hcoherent Haligned Hfetch)
    as (txns & tlb & ic & final & trace & Hmain & Hrun & Hobserve & Hschedule & Hexact & Hcache & _).
  exists txns, tlb, ic, final, trace.
  exact (conj Hmain (conj Hrun (conj Hobserve (conj Hschedule (conj Hexact Hcache))))).
Qed.
