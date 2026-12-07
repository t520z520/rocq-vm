(** * Clocked board retirement for CSR operations on trap-context registers *)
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
  CsrEquiv_TrapCsrs CsrEquiv_SepcScause CsrEquiv_SupervisorRw CsrEquiv_SupervisorVecSatp MachineRegisterEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require LrScEquiv WfiBoundary CsrExecCore.

Import ListNotations.
Open Scope Z_scope.

Inductive scalar_trap_csr :=
  | TrapMCause | TrapSCause | TrapMTval | TrapSTval | TrapMEpc | TrapSEpc | TrapSScratch | TrapMScratch
  | TrapMTvec | TrapSTvec.

Definition scalar_trap_csr_supervisor target : bool :=
  match target with TrapSCause | TrapSTval | TrapSEpc | TrapSScratch | TrapSTvec => true | _ => false end.

Definition scalar_trap_csr_addr target : csr_addr :=
  match target with
  | TrapMCause => trap_mcause_addr
  | TrapSCause => plain_scause_addr
  | TrapMTval => trap_mtval_addr
  | TrapSTval => plain_stval_addr
  | TrapMEpc => trap_mepc_addr
  | TrapSEpc => plain_sepc_addr
  | TrapSScratch => plain_sscratch_addr
  | TrapMScratch => plain_mscratch_addr
  | TrapMTvec => trap_mtvec_addr
  | TrapSTvec => sup_stvec_addr
  end.

Definition scalar_trap_csr_register target : ST.register_bitvector_64 :=
  match target with
  | TrapMCause => ST.mcause
  | TrapSCause => ST.scause
  | TrapMTval => ST.mtval
  | TrapSTval => ST.stval
  | TrapMEpc => ST.mepc
  | TrapSEpc => ST.sepc
  | TrapSScratch => ST.sscratch
  | TrapMScratch => ST.mscratch
  | TrapMTvec => ST.mtvec
  | TrapSTvec => ST.stvec
  end.

Definition scalar_trap_csr_get cs target : word64 :=
  match target with
  | TrapMCause => csr_mcause cs
  | TrapSCause => csr_scause cs
  | TrapMTval => csr_mtval cs
  | TrapSTval => csr_stval cs
  | TrapMEpc => csr_mepc cs
  | TrapSEpc => csr_sepc cs
  | TrapSScratch => csr_sscratch cs
  | TrapMScratch => csr_mscratch cs
  | TrapMTvec => csr_mtvec cs
  | TrapSTvec => csr_stvec cs
  end.

Definition scalar_trap_csr_lookup s target : word64 :=
  ST.register_lookup (ST.R_bitvector_64 (scalar_trap_csr_register target)) s.

Definition scalar_trap_csr_set s target (value : word64) : ST.regstate :=
  ST.register_set (ST.R_bitvector_64 (scalar_trap_csr_register target)) value s.

Definition scalar_trap_csr_old h target (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
  else scalar_trap_csr_get (hart_csr h) target.

Definition R_scalar_trap_csr cs s target : Prop :=
  scalar_trap_csr_lookup s target = scalar_trap_csr_get cs target.

Local Lemma scalar_trap_csr_write_frame cs cs' target value :
  csr_write cs PrivM (scalar_trap_csr_addr target) value = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit cs /\
  csr_mip_sw cs' = csr_mip_sw cs /\ sstc_enabled cs' = sstc_enabled cs.
Proof. destruct target; intros Hwrite; inversion Hwrite; repeat split. Qed.

Local Lemma scalar_trap_csr_hart_lookup h s target :
  R_hart h s -> R_scalar_trap_csr (hart_csr h) s target.
Proof.
  intros Hrel. unfold R_scalar_trap_csr, scalar_trap_csr_lookup.
  destruct target; cbn [scalar_trap_csr_register scalar_trap_csr_get].
  - exact (R_mc_mcause _ _ (R_hart_machine_csrs _ _ Hrel)).
  - exact (R_hart_scause _ _ Hrel).
  - exact (R_mc_mtval _ _ (R_hart_machine_csrs _ _ Hrel)).
  - exact (R_hart_stval _ _ Hrel).
  - exact (R_mc_mepc _ _ (R_hart_machine_csrs _ _ Hrel)).
  - exact (R_hart_sepc _ _ Hrel).
  - exact (R_hart_sscratch _ _ Hrel).
  - exact (R_hart_mscratch _ _ Hrel).
  - exact (R_mc_mtvec _ _ (R_hart_machine_csrs _ _ Hrel)).
  - exact (R_hart_stvec _ _ Hrel).
Qed.

Theorem scalar_sail_board_trap_csr_checked_fetch `{FloatOps} ram_size sys h s step_no
    (rd : reg_id) (target : scalar_trap_csr) tlb' ic txns cs'
    (raw : word32) (sail_insn : ST.instruction) (source_insn : Instr) (source_value : word64) (do_write : bool) :
  let board := sail_rva20s64_board_config ram_size in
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
  let priv := hart_priv h in
  let old := scalar_trap_csr_old h target rd in
  let next_pc := bv_add_Z (hart_pc h) 4 in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_write := write_xreg (set_csr h_read cs') rd old in
  let retired := retire_to h_write next_pc in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  scalar_source_single_hart sys ->
  sys_harts sys !! 0%nat = Some h ->
  hart_sbuf h = [] ->
  R_hart h s ->
  R_sail_board_devices sys s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  scalar_mip_software_frame (hart_csr h) s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  hart_priv h = PrivM ->
  (if do_write then csr_write cs PrivM (scalar_trap_csr_addr target) source_value = Some cs'
    else cs' = cs) ->
  (R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace decode_trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace) ->
  (forall initial,
    R_hart h_read initial ->
    (scalar_trap_csr_supervisor target = true -> exists tr, sail_run (with_registers reject_effects)
      (Sail.currentlyEnabled ST.Ext_S) initial true initial tr) ->
    let changed := if do_write then scalar_trap_csr_set initial target (scalar_trap_csr_get cs' target)
      else initial in
    let body := sail_xwrite changed rd old in
    (exists trace, sail_run handle (Sail.execute sail_insn) (initial, mem)
      Sail.RETIRE_SUCCESS (body, mem) trace) /\ R_hart h_write body /\
    sail_nextpc body = sail_nextpc initial) ->
  (fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired) ->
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
    R_hart h_final final /\
    R_sail_board_devices sys_final final /\
    R_scalar_direct_translation_cache (hart_tlb h_final) final /\
    scalar_mip_software_frame (hart_csr h_final) final /\
    sail_pc final = next_pc /\
    sail_xread final rd = old /\
    scalar_trap_csr_lookup final target = scalar_trap_csr_get cs' target /\
    scalar_board_controls_preserved s final /\
    WfiBoundary.R_wfi_boundary h_final final /\
    (LrScEquiv.R_sail_reservation (hart_reservation h) s -> LrScEquiv.R_sail_reservation (hart_reservation h_final) final) /\
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final =
      ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s.
Proof.
  intros board cfg irqs mtime rom ram s_irq sampled handle mem bus cs priv old next_pc
    h_read h_write retired h_final sys_final Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware
    HS Hwait Hnone Hmachine Hwrite
    Hfetch_opcode Hexecute_callback Hsource_callback Htrace_success Hcy Hir.
  assert (Hcsr_frame : csr_mcountinhibit cs' = csr_mcountinhibit cs /\
    csr_mip_sw cs' = csr_mip_sw cs /\ sstc_enabled cs' = sstc_enabled cs).
  { destruct do_write.
    - exact (scalar_trap_csr_write_frame _ _ _ _ Hwrite).
    - now rewrite Hwrite. }
  destruct Hcsr_frame as (Hcount & Hsw & Hiom).
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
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
  assert (Hsample_misa : ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s).
  { unfold sampled, s_irq.
    now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. }
  destruct (Hfetch_opcode Hsample Hsample_cache)
    as (Hsource_fetch & Hbus & fetched & tf & tdecode & Hfetch & Hfetched_cache & Hframe & Hdecode_regs).
  set (initial := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  set (changed := if do_write then scalar_trap_csr_set initial target (scalar_trap_csr_get cs' target)
    else initial).
  assert (Hstate_frame : forall r,
    ST.register_beq r (ST.R_bitvector_64 (scalar_trap_csr_register target)) = false ->
    ST.register_lookup r changed = ST.register_lookup r initial).
  { intros r Hneq. unfold changed, scalar_trap_csr_set.
    destruct do_write; [now apply register_lookup_set_other | reflexivity]. }
  set (body := sail_xwrite changed rd old).
  set (final := tick_clock_state (successful_try_step_state body)).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched initial tlb' ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hinitial & Hfall & Hinitial_frame).
  assert (Hmisa_initial : ST.register_lookup sail_r_misa initial = ST.register_lookup sail_r_misa s).
  { unfold initial, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    rewrite Hframe by discriminate. exact Hsample_misa. }
  assert (HS_body : scalar_trap_csr_supervisor target = true -> exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled ST.Ext_S) initial true initial tr).
  { intros _. exact (Ext_S_true_runs reject_effects initial _ Hmisa_initial HS). }
  assert (Hexecuted :
    (exists trace, sail_run handle (Sail.execute sail_insn) (initial, mem)
      Sail.RETIRE_SUCCESS (body, mem) trace) /\ R_hart h_write body /\
    sail_nextpc body = sail_nextpc initial).
  { exact (Hexecute_callback initial Hinitial HS_body). }
  destruct Hexecuted as ((te & Hexec) & Hbody & Hnext).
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
    rewrite !Hstate_frame by (destruct target; reflexivity).
    exact Hcycle0. }
  assert (Hretire : ST.register_lookup sail_minstret_increment_reg body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h_write)) 2)).
  { rewrite Hcsr, Hcount.
    change (ST.register_lookup sail_minstret_increment_reg (sail_xwrite changed rd old) =
      negb (bv_bit (csr_mcountinhibit cs) 2)).
    rewrite (sail_xwrite_lookup_other_bucket changed rd old sail_minstret_increment_reg) by
      (intros; discriminate).
    rewrite Hstate_frame by (destruct target; reflexivity).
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
    - apply LabeledBoundaryBus. exact (Hsource_callback Hsource_fetch).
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
    ST.register_beq r (ST.R_bitvector_64 (scalar_trap_csr_register target)) = false ->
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
    - constructor; rewrite Hchanged_lookup by (destruct target; reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !Hchanged_lookup by (destruct target; reflexivity || discriminate). }
  assert (Htlb_final : hart_tlb h_final = tlb').
  { unfold h_final, retired, h_write, h_read, retire_to, set_sbuf, set_pc, set_csr, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Htlb_final. apply scalar_ram_load_clock_preserves_direct_cache.
    apply (scalar_direct_cache_lookup_frame tlb' fetched); [|exact Hfetched_cache].
    rewrite Hstate_frame by (destruct target; reflexivity). unfold initial, put_sail_nextpc.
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
      apply Hchanged_lookup; destruct target; reflexivity || discriminate. }
  assert (Hmhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final =
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s).
  { unfold final.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    change (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) (sail_xwrite changed rd old) =
      ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s).
    rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia).
    now rewrite Hchanged_lookup by (destruct target; reflexivity || discriminate). }
  assert (Hwaiting : WfiBoundary.R_wfi_boundary h_final final).
  { apply WfiBoundary.R_wfi_boundary_active.
    unfold h_final, retired, h_write, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hwait. }
  assert (Hreserve : LrScEquiv.R_sail_reservation (hart_reservation h) s -> LrScEquiv.R_sail_reservation (hart_reservation h_final) final).
  { unfold LrScEquiv.R_sail_reservation. intro Hreservation.
    assert (Hsource_reservation : hart_reservation h_final = hart_reservation h).
    { unfold h_final, retired, h_write, retire_to, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
    rewrite Hsource_reservation. unfold final.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    change (ST.register_lookup LrScEquiv.sail_reservation_addr_reg (sail_xwrite changed rd old) =
      hart_reservation h).
    rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate).
    rewrite Hchanged_lookup by (destruct target; reflexivity || discriminate).
    exact Hreservation. }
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
      rewrite Hstate_frame by (destruct target; reflexivity). unfold initial, put_sail_nextpc.
      rewrite register_lookup_set_other, Hframe by (reflexivity || discriminate).
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final h_final final).
  { exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s
      h_final final ram trace Hschedule Hmacro eq_refl Hrelated_final Hdevices_final Hfinal_cache
      Hfinal_controls Hfinal_mip). }
  exists final, trace. split; [exact Hmain|]. split; [exact Hmacro|]. split; [exact Houtcome|].
  split; [exact Hexecution|]. split; [exact Hrelated_final|].
  split; [exact Hdevices_final|]. split; [exact Hfinal_cache|]. split; [exact Hfinal_mip|].
  split.
    + symmetry. exact (R_hart_pc _ _ Hrelated_final).
    + split.
      * rewrite <- (R_hart_xregs _ _ Hrelated_final rd).
        unfold read_xreg, old, scalar_trap_csr_old.
        destruct (bool_decide (bv_unsigned rd = 0)) eqn:Hrd_zero; [reflexivity|].
        unfold h_final, retired, h_write, retire_to, set_sbuf, set_pc, set_csr, write_xreg.
        cbv [old scalar_trap_csr_old]. rewrite !Hrd_zero. cbn. first [reflexivity | now rewrite bool_decide_true].
      * split; [|exact (conj Hfinal_controls (conj Hwaiting (conj Hreserve Hmhartid)))].
        pose proof (scalar_trap_csr_hart_lookup h_final final target Hrelated_final) as Hcause.
        unfold R_scalar_trap_csr in Hcause. rewrite Hcause.
        unfold h_final, retired, retire_to.
        cbn [set_sbuf set_pc set_csr hart_csr bump_counters bump_counters_with set_counters].
        rewrite Hcsr. destruct target; reflexivity.
Qed.

Theorem scalar_sail_board_trap_csr_update_checked_fetch `{FloatOps} ram_size sys h s step_no
    (rd : reg_id) (target : scalar_trap_csr) tlb' ic txns cs'
    (raw : word32) (sail_insn : ST.instruction) (source_insn : Instr) (source_value : word64) :
  let board := sail_rva20s64_board_config ram_size in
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
  let priv := hart_priv h in
  let old := scalar_trap_csr_old h target rd in
  let next_pc := bv_add_Z (hart_pc h) 4 in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_write := write_xreg (set_csr h_read cs') rd old in
  let retired := retire_to h_write next_pc in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  scalar_source_single_hart sys ->
  sys_harts sys !! 0%nat = Some h ->
  hart_sbuf h = [] ->
  R_hart h s ->
  R_sail_board_devices sys s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  scalar_mip_software_frame (hart_csr h) s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  hart_priv h = PrivM ->
  csr_write cs PrivM (scalar_trap_csr_addr target) source_value = Some cs' ->
  (R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace decode_trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace) ->
  (forall initial,
    R_hart h_read initial ->
    (scalar_trap_csr_supervisor target = true -> exists tr, sail_run (with_registers reject_effects)
      (Sail.currentlyEnabled ST.Ext_S) initial true initial tr) ->
    let body := sail_xwrite (scalar_trap_csr_set initial target (scalar_trap_csr_get cs' target)) rd old in
    (exists trace, sail_run handle (Sail.execute sail_insn) (initial, mem)
      Sail.RETIRE_SUCCESS (body, mem) trace) /\ R_hart h_write body /\
    sail_nextpc body = sail_nextpc initial) ->
  (fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired) ->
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
    R_hart h_final final /\
    R_sail_board_devices sys_final final /\
    R_scalar_direct_translation_cache (hart_tlb h_final) final /\
    scalar_mip_software_frame (hart_csr h_final) final /\
    sail_pc final = next_pc /\
    sail_xread final rd = old /\
    scalar_trap_csr_lookup final target = scalar_trap_csr_get cs' target /\
    scalar_board_controls_preserved s final /\
    WfiBoundary.R_wfi_boundary h_final final /\
    (LrScEquiv.R_sail_reservation (hart_reservation h) s -> LrScEquiv.R_sail_reservation (hart_reservation h_final) final) /\
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final =
      ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s.
Proof.
  intros board cfg irqs mtime rom ram s_irq sampled handle mem bus cs priv old next_pc
    h_read h_write retired h_final sys_final Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware
    HS Hwait Hnone Hmachine Hwrite Hfetch Hexec Hsource Htrace Hcy Hir.
  exact (scalar_sail_board_trap_csr_checked_fetch ram_size sys h s step_no rd target tlb' ic txns cs'
    raw sail_insn source_insn source_value true Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware
    HS Hwait Hnone Hmachine Hwrite Hfetch Hexec Hsource Htrace Hcy Hir).
Qed.
