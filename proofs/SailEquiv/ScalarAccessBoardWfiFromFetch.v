(** * Generated WFI entry after matched Bare or translated instruction fetch *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  HartStateEquiv MachineRegisterEquiv ClockBridge PCBridge FenceEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull SailIrqUpdate
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardWfiEntryFull
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude ScalarAccessBoardTranslationProfile
  ScalarAccessBoardSoftwareMip ScalarAccessUpdateMip ScalarAccessSampledNoIrq
  ScalarAccessActiveLoad ScalarAccessFetchDataFrame ScalarAccessPmaRangeComposition
  EcallEbreakEquiv PrivEquiv_MretSretMacro WfiEquiv WfiBoundary WfiEquiv_ActiveBody ActiveOpImm.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require Import LrScEquiv ScalarAccessBoardWfiBoundary ScalarAccessBoardControls.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_wfi_entry_macro_from_fetch `{FloatOps}
    ram_size sys h s step_no tlb ic txns :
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
  let h_body := set_icache (set_tlb h tlb) ic in
  let h' := enter_wfi cfg h_body 4 in
  let sys' := scalar_source_board_tick (scalar_source_board h' sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_priv h = PrivM \/ hart_priv h = PrivS ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some I_WFI) tlb ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched tr,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) tr /\
      R_scalar_direct_translation_cache tlb fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HWfiEntered txns) h' ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem true final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem true trace HWfiEntered /\
    scalar_board_macro_execution board step_no sys h s sys' h' final /\
    R_scalar_board_boundary sys' h' final /\
    R_wfi_boundary h' final /\
    scalar_board_controls_preserved s final /\
    (R_sail_reservation (hart_reservation h) s -> R_sail_reservation (hart_reservation h') final).
Proof.
  intros board cfg irqs mtime ram mem handle bus raw s_irq h_body h' sys'
    Hsize Hboundary HS Hwait Hnone Hpriv Hmatched Hsuccess Hcycle.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware].
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  set (sampled := sample_retirement_state s_irq).
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  assert (Hsample_cache : R_scalar_direct_translation_cache (hart_tlb h) sampled).
  { eapply (scalar_direct_cache_lookup_frame (hart_tlb h) s); [|exact Hcache].
    unfold sampled, s_irq.
    now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. }
  assert (Hsample_controls : scalar_board_sv39_controls sampled).
  { eapply scalar_board_sv39_controls_frame; [apply scalar_board_controls_through_irq_sample|exact Hcontrols]. }
  destruct (Hmatched sampled Hsample Hsample_cache Hsample_controls)
    as (Hsource_fetch & Hbus & fetched & tf & Hfetch & Hfetched_cache & Hframe).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  set (info := active_base_instruction_info sampled raw (ST.WFI tt) false).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched body tlb ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & Hnext & _).
  assert (Hbody_cache : R_scalar_direct_translation_cache tlb body).
  { eapply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hreturn_frame : forall r, r <> sail_tlb_reg ->
    ST.register_lookup r body = ST.register_lookup r
      (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4))).
  { intros r Htlb.
    assert (Hpc : sail_pc fetched = sail_pc sampled)
      by (unfold sail_pc; exact (Hframe sail_pc_reg ltac:(discriminate))).
    unfold body, put_sail_nextpc. rewrite Hpc.
    destruct (ST.register_beq r sail_nextpc_reg) eqn:Hr.
    - apply register_beq_true_eq in Hr. subst r. now rewrite !register_lookup_set_same.
    - rewrite !register_lookup_set_other by exact Hr.
      exact (Hframe r Htlb). }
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
      change (ST.register_lookup sail_priv_reg body = ST.Machine).
      now rewrite Hbody_priv, HM.
    - apply sail_execute_WFI_supervisor_runs.
      change (ST.register_lookup sail_priv_reg body = ST.Supervisor).
      now rewrite Hbody_priv, HSup. }
  destruct Hexec_regs as (te & Hexec_regs).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hexec_regs) as Hexec.
  destruct (sail_run_hart_active_scalar_base handle
    ltac:(intros T e [regs memory]; reflexivity) ltac:(intros; reflexivity)
    ltac:(intros; reflexivity)
    sampled mem fetched mem fetched mem body mem step_no raw (ST.WFI tt) false td [] tf
    [] te (outcome := ST.Enter_Wait ST.WAIT_WFI)
    Hdispatch Hreenter Hfetch Hdecode Hlanding I Hexec) as (tb & Hactive).
  assert (Hfilter : Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) (sail_wfi_wait_state body info))
    (ST.register_lookup sail_priv_reg (sail_wfi_wait_state body info)) = ('b"0")).
  { unfold sail_wfi_wait_state.
    rewrite !register_lookup_set_other by reflexivity.
    rewrite !Hreturn_frame by discriminate.
    unfold put_sail_nextpc. rewrite !register_lookup_set_other by reflexivity.
    unfold sampled. now rewrite !sample_retirement_lookup_other by reflexivity. }
  assert (Hinitial : R_scalar_board_boundary sys h s) by (constructor; assumption).
  assert (Hsoftware_irq : scalar_mip_software_frame (hart_csr h) s_irq).
  { eapply scalar_software_mip_frame_of_boundary; eassumption. }
  destruct (scalar_sail_board_wfi_entry_macro_from_runs ram_size sys h s step_no
    txns raw tlb ic s_irq body info ti tb Hsize Hinitial Hnone Hwait Hpriv eq_refl
    Hsource_fetch Hbus Hsuccess Hirq (R_hart_active h s_irq Hirq_rel Hwait)
    Hactive Hbody Hfilter ltac:(intros; reflexivity) Hbody_cache Hreturn_frame Hsoftware_irq)
    as (trace & Hsource & Hsail & Hobserved & _ & Hboundary_final & Hexecution & _).
  eexists _, trace. split; [exact Hsource|]. split; [exact Hsail|].
  split; [exact Hobserved|]. split; [exact Hexecution|]. split; [exact Hboundary_final|].
  split.
  - apply R_wfi_boundary_entry; [reflexivity| |exact Hnext].
    unfold info, raw, active_base_instruction_info, wfi_base_word. reflexivity.
  - split.
    + apply scalar_wfi_entry_controls_frame.
      exact (scalar_board_controls_through_translation s sampled body ltac:(intros; reflexivity) Hreturn_frame).
    + unfold R_sail_reservation. intro Hreservation.
      change (hart_reservation h') with (hart_reservation h).
      unfold sail_wfi_wait_state.
      rewrite tick_clock_lookup_other, register_lookup_set_other, Hreturn_frame
        by (reflexivity || discriminate).
      unfold put_sail_nextpc, sampled, s_irq.
      rewrite register_lookup_set_other, sample_retirement_lookup_other,
        ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity.
      exact Hreservation.
Qed.
