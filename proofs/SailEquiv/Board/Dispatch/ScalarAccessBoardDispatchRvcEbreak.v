(** * Clocked board dispatch of the compressed software breakpoint *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge FenceEquiv MachineRegisterEquiv
  SeqMacro SeqMacroOutcome BoundaryOutcomeAgreement StoreBuffer
  LrScEquiv WfiBoundary EcallEbreakEquiv EcallEbreakEquiv_CDecode EcallEbreakEquiv_RvcActiveMacro
  IrqEquivTimerProfile IrqEquivActive IrqEquivSourceMipBridge IrqEquivUpdateFull
  SailIrqUpdate SailBoardInputs SigEquiv
  BoardCurrentPcAlignment BoardTrapVectorModes BoardMstatusGvaPreservation
  BoardMstatusSdPreservation ScalarMstatusModePreservation ActualResetRHart
  PrivEquiv_MretSretMacro JumpAlignment
  ScalarAccessBoardInitialBare ScalarAccessBoardBoundary ScalarAccessBoardMisaProfile
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile
  ScalarAccessBoardFetchReplay ScalarAccessBoardOrdinaryTrapFinalize
  ScalarAccessBoardTranslationProfile ScalarAccessBoardControls ScalarAccessBoardSoftwareMip
  ScalarAccessBoardCachePostlude ScalarAccessCounterGates
  ScalarAccessSampledNoIrq ScalarAccessUpdateMip ScalarAccessDirectTranslationCache
  ScalarAccessFetchDataFrame ScalarAccessPmaRangeComposition ScalarAccessOrdinaryTrapHandler
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessRvcControlDecode.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_dispatch_reachable_c_ebreak `{FloatOps}
    initial_ram disk sectors sys h s step_no txns half tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  half = c_ebreak_half ->
  scalar_board_fetch_replay sys h txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
    (ST.F_RVC half) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hreach [[[Hboundary Hzero] Hmisa] Hreservation] Hwait Hnone -> [Htrace [_ Hreplay]].
  pose proof (scalar_boundary_hart0 _ _ _ Hboundary) as Hlookup.
  unfold scalar_board_reset_sys in Hreach.
  pose proof (reachable_board_current_pc_legal board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys 0%nat h eq_refl Hreach Hlookup) as Hepc.
  pose proof (reachable_system_mstatus_sd_synced board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hsd.
  destruct (reachable_system_scalar_mstatus_mode_legal board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as [Hmpv _].
  pose proof (reachable_board_hart_gva_clear board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hgva.
  destruct (reachable_system_trap_vector_modes_supported board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as [HMvec HSvec].
  pose proof (scalar_board_misa_matches_platform sys h s Hboundary Hmisa) as Hmisa_value.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa_value; reflexivity).
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware].
  set (cfg := board_to_platform_cfg board 0).
  set (irqs := derive_irqs board sys 0).
  set (mtime := clint_mtime (sys_clint sys)).
  set (ram := sys_ram sys).
  set (mem := mkSailPhysicalMemory (sys_rom sys) ram).
  set (handle := sail_scalar_physical_effects board).
  set (bus := ram_bus_step (vb_ram_base board) (vb_ram_size board)).
  set (s_irq := sail_mip_before_callback s).
  set (sampled := sample_retirement_state s_irq).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  assert (Hsample_cache : R_scalar_direct_translation_cache (hart_tlb h) sampled).
  { apply (scalar_direct_cache_lookup_frame (hart_tlb h) s); [|exact Hcache].
    unfold sampled. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).
  destruct (Hreplay sampled Hsample Hsample_cache
    (scalar_board_sv39_controls_frame s sampled (scalar_board_controls_through_irq_sample s) Hcontrols))
    as (Hsource & Hbus & fetched & tf & Hfetch & _ & Hfetched_cache & Hframe).
  assert (Hmisa_fetched : ST.register_lookup sail_r_misa fetched = rva20s64_misa).
  { rewrite Hframe by discriminate. unfold sampled, s_irq.
    now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. }
  assert (HC : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa fetched) = Z_to_bv 1 1).
    rewrite Hmisa_fetched. apply bv_eq. reflexivity. }
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2)).
  destruct (scalar_fetch_data_hart_frame_at 2 h s_irq fetched body tlb ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & _ & Hbody_frame).
  assert (Hbody_lookup : forall r, r <> sail_tlb_reg -> r <> sail_nextpc_reg ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r body = ST.register_lookup r s).
  { intros r Htlb Hnext Hinc Hnot_mip. rewrite Hbody_frame by assumption.
    unfold s_irq. rewrite sample_retirement_lookup_other by exact Hinc.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hbody_cache : R_scalar_direct_translation_cache tlb body).
  { apply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hbody_controls : scalar_board_controls_preserved s body).
  { intros r Hin. unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hbody_lookup; reflexivity || discriminate. }
  assert (Hbody_dev : R_sail_board_devices sys body).
  { destruct Hdev as [[Hmsip Hcmp Htime] Hsig]. constructor.
    - constructor; rewrite Hbody_lookup by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !Hbody_lookup by (reflexivity || discriminate). }
  assert (Hbody_mip : scalar_mip_software_frame (hart_csr h_read) body).
  { apply (scalar_software_mip_frame_congr (hart_csr h) _ s_irq body); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw. rewrite Hbody_frame by discriminate.
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hbody_res : R_sail_reservation (hart_reservation h_read) body).
  { unfold R_sail_reservation in *. rewrite Hbody_lookup by (discriminate || reflexivity).
    exact Hreservation. }
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
    (MachineWord.N_to_word 1 1) = true).
  { now rewrite Hbody_lookup by (reflexivity || discriminate). }
  set (code := exception_code ExcBreakpoint).
  set (exc := ST.E_Breakpoint ST.Brk_Software).
  set (ctx := scalar_address_exception_context exc (hart_pc h)).
  assert (Hpriv : ST.register_lookup sail_priv_reg_eb body = sail_privilege_of (hart_priv h))
    by exact (R_hart_privilege _ _ Hbody).
  assert (Hpc : sail_pc body = hart_pc h) by (symmetry; exact (R_hart_pc _ _ Hbody)).
  assert (Hctx : ebreak_ctx (sail_privilege_of (hart_priv h)) (sail_pc body) = ctx).
  { rewrite Hpc. unfold ctx, exc. destruct (hart_priv h); reflexivity. }
  destruct (sail_execute_EBREAK_runs body _ Hpriv) as (te & Hexecute).
  change (ST.register_lookup sail_pc_reg body) with (sail_pc body) in Hexecute.
  rewrite Hctx, <- Hpriv in Hexecute.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexecute) as Hexec.
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (rvc_control_run_hart_active board mem sampled fetched step_no c_ebreak_half
    c_ebreak_instruction c_ebreak_redirected (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body))
    body false td [] tf te HC (sail_decode_c_ebreak_configured fetched Hmisa_fetched)
    c_ebreak_execute_redirects Hdispatch Hreenter Hfetch Hlanding Hexec) as (info & tb & Hactive).
  set (trapped := apply_trap h_read false code (hart_pc h)).
  set (observation := mkHartMacroObservation (HTrap false code (hart_pc h)) txns).
  assert (Hsource_macro : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus
    h ram observation trapped ram).
  { assert (Hempty : hart_sbuf trapped = []).
    { unfold trapped. rewrite hart_sbuf_apply_trap. exact Hbuffer. }
    unfold observation. rewrite <- (set_sbuf_nil_of_empty trapped Hempty) at 1.
    replace txns with (txns ++ map drain_txn (hart_sbuf trapped)) at 1
      by now rewrite Hempty, app_nil_r.
    eapply LabeledMacro with (event := HBus txns) (h1 := trapped) (b1 := ram).
    - exact Hbuffer.
    - apply LabeledBoundaryBus.
      assert (Hdecode : decode16 c_ebreak_half = Some I_EBreak) by reflexivity.
      rewrite Hdecode in Hsource. eapply StepUsing_EBreak; eassumption.
    - exact Hbus.
    - rewrite Hempty. constructor. }
  assert (Hrequests : scalar_ram_macro_requests board txns).
  { exact (scalar_successful_ram_transactions_routable board txns ram ram Htrace Hbus). }
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys (scalar_source_board_tick (scalar_source_board trapped sys ram))).
  { exact (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000
      (scalar_sail_board_ram_trace_routes _) sys h trapped observation ram
      Hsingle Hhart0 Hrequests Hsource_macro). }
  pose proof (scalar_board_clock_filters_preserved s body Hbody_controls Hzero) as Hzero_body.
  destruct (scalar_sail_board_ordinary_trap_finalize_from_active board sys h h_read s s_irq body
    step_no ExcBreakpoint exc (hart_pc h) info ti tb
    ScalarSoftwareBreakpoint Hbody Hwait Hbody_dev Hbody_mip Hbody_cache Hbody_controls Hbody_res HS_body
    Hepc Hsd ltac:(intros _; exact (conj Hmpv Hgva))
    ltac:(destruct (_ && _); [now apply stvec_mode_supported_values | now apply mtvec_mode_supported_values])
    (proj1 (scalar_board_clock_filter_bits_clear body _ Hzero_body))
    Hirq (R_hart_active h s_irq Hirq_rel Hwait) Hactive Hschedule)
    as (final & trace & _ & _ & _ & Hround & Hsaved & Hreserve).
  eexists _, _, final. exact (conj Hround (conj Hsaved Hreserve)).
Qed.
