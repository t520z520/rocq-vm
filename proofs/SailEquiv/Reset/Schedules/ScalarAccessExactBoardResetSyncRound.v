(** * Cold-reset machine ECALL and EBREAK with slot 16-safe macro replay *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  ClockBridge PCBridge SailPhysicalBus SailScalarPhysicalBus
  EcallEbreakEquiv EcallEbreakEquiv_ActiveMacro EcallEbreakEquiv_TrapDispatch
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaBoundary
  ScalarAccessPmpSlot16Trace
  ScalarAccessActiveBaseSlot16Trace ScalarAccessTryStepNonretiringSlot16Trace
  HartStateEquiv MachineRegisterEquiv ActiveOpImm IrqEquivTimerProfile TryStepIllegal
  ScalarAccessBoardExactPma ScalarAccessUpdateMipRegisterFrame ScalarAccessInterruptSlot16Trace
  BareFetch FetchWordAgreement TrapEquivEntry IrqEquivUpdateFull IrqEquivTrapBoundary
  ScalarAccessPmpSlot16 ScalarAccessExceptionControlSlot16Trace
  BoundaryOutcomeAgreement ScalarAccessMacroObservation ScalarAccessRetiredMacro
  ScalarAccessResetSyncHandlerSlot16
  ScalarAccessExactBoardResetSyncSourceFetch ScalarAccessExactBoardResetDispatchSlot16
  ScalarAccessExactBoardResetAlignedFetchSlot16 ScalarAccessSyncInstructionSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_register_run_embeds_into_physical cfg mem A (m : ST.M A)
    s v s' tr :
  sail_run (with_registers reject_effects) m s v s' tr ->
  sail_run (sail_scalar_physical_effects cfg) m (s, mem) v (s', mem) tr.
Proof.
  apply (sail_run_embed (with_registers reject_effects)
    (sail_scalar_physical_effects cfg) (fun s => (s, mem))).
  intros U oc sr answer sr' H. destruct oc;
    cbn [with_registers reject_effects] in H; try discriminate;
    inversion H; subst; reflexivity.
Qed.

Local Lemma reset_sync_outcome k pc :
  sail_exception_outcome (sync_instruction_context k pc) =
    HTrap false (sync_instruction_cause k) (sync_instruction_tval k pc).
Proof.
  destruct k; reflexivity.
Qed.

Local Lemma reset_sync_round_observes board s mem irq body final k pc source_pc
    info ti tb trace :
  pc = source_pc ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt)
    (s, mem) tt (irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt ->
  sail_run (sail_scalar_physical_effects board) (Sail.run_hart_active 0)
    (sample_retirement_state irq, mem)
    (ST.Step_Execute (ST.Trap (ST.Machine, sync_instruction_context k pc, pc), info))
    (body, mem) tb ->
  sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
    s mem false final mem trace ->
  sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) 0 false
    s mem false trace (HTrap false (sync_instruction_cause k) (sync_instruction_tval k source_pc)).
Proof.
  intros <- Hupdate Hactive Hbody Hmacro.
  eapply (sail_scalar_macro_observes_active board 0 false (fun _ => true)
    s mem irq mem body mem final mem _ false ti tb trace _ Hupdate Hactive Hbody Hmacro).
  change (Some (sail_exception_outcome (sync_instruction_context k pc)) =
    Some (HTrap false (sync_instruction_cause k) (sync_instruction_tval k pc))).
  now rewrite reset_sync_outcome.
Qed.

Local Lemma reset_sync_selected_handler_safe board mem k s pc dest info :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s)
    (Z_to_bv 64 (sync_instruction_cause k)) = Some dest ->
  Sail.transform_exception_context (sync_instruction_context k pc) info =
    ST.returnM (sync_instruction_context k pc) ->
  exists th,
    sail_run (sail_scalar_physical_effects board)
      (ST.Defs.bind (Sail.transform_exception_context
        (sync_instruction_context k pc) info) (fun ctx' =>
        ST.Defs.bind (Sail.exception_handler ST.Machine ctx' pc) Sail.set_next_pc))
      (s, mem) tt
      (put_sail_nextpc (sync_write_state s pc (Z_to_bv 6 (sync_instruction_cause k))
        (sync_instruction_tval k pc)) dest, mem) th /\
    Forall scalar_pmp_slot16_event_safe th.
Proof.
  intros Hpriv HS Hvec Htransform.
  destruct (sail_machine_sync_instruction_exception_handler_slot16_safe_run
    board mem k s pc dest Hpriv HS Hvec) as (th0 & Hselected & Hsafe_selected).
  set (core := sync_write_state s pc (Z_to_bv 6 (sync_instruction_cause k))
    (sync_instruction_tval k pc)).
  destruct (sail_scalar_set_next_pc_slot16_safe_run board mem core dest)
    as (tn & Hnext & Hsafe_next).
  exists (th0 ++ tn). split.
  - rewrite Htransform.
    change (sail_run (sail_scalar_physical_effects board)
      (ST.Defs.bind (Sail.exception_handler ST.Machine (sync_instruction_context k pc) pc)
        Sail.set_next_pc) (s, mem) tt (put_sail_nextpc core dest, mem) (th0 ++ tn)).
    eapply sail_run_bind; [exact Hselected|exact Hnext].
  - apply Forall_app. exact (conj Hsafe_selected Hsafe_next).
Qed.

Local Lemma reset_sync_macro_safe board mem s irq body handler_end k pc info
    ti tb dest :
  handler_end = put_sail_nextpc
    (sync_write_state body pc (Z_to_bv 6 (sync_instruction_cause k))
      (sync_instruction_tval k pc)) dest ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt)
    (s, mem) tt (irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt ->
  sail_run (sail_scalar_physical_effects board) (Sail.run_hart_active 0)
    (sample_retirement_state irq, mem)
    (ST.Step_Execute (ST.Trap (ST.Machine, sync_instruction_context k pc, pc), info))
    (body, mem) tb ->
  ST.register_lookup SailPostlude.sail_hart_state_reg handler_end = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg handler_end = None ->
  ST.register_lookup sail_priv_reg body = ST.Machine ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true ->
  Sail.tvec_addr (ST.register_lookup sail_mtvec_reg body)
    (Z_to_bv 64 (sync_instruction_cause k)) = Some dest ->
  Forall scalar_pmp_slot16_event_safe ti ->
  Forall scalar_pmp_slot16_event_safe tb ->
  exists trace,
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false (tick_clock_state (interrupt_try_step_state handler_end)) mem trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros -> Hupdate Hactive_irq Hbody Hafter Hno_trigger Hpriv_body HS_body
    Hvec_body Hsafe_update Hsafe_body.
  set (handler_end := put_sail_nextpc
    (sync_write_state body pc (Z_to_bv 6 (sync_instruction_cause k))
      (sync_instruction_tval k pc)) dest) in *.
  assert (Hkind : sail_nonretiring_handler
      (ST.Step_Execute
        (ST.Trap (ST.Machine, sync_instruction_context k pc, pc), info))
      (ST.Defs.bind (Sail.transform_exception_context (sync_instruction_context k pc) info)
        (fun ctx' => ST.Defs.bind (Sail.exception_handler ST.Machine ctx' pc) Sail.set_next_pc))).
  { constructor. }
  assert (Htransform : Sail.transform_exception_context
      (sync_instruction_context k pc) info = ST.returnM (sync_instruction_context k pc)).
  { apply transform_exception_context_no_h. }
  destruct (reset_sync_selected_handler_safe board mem k body pc dest
      info Hpriv_body HS_body Hvec_body Htransform) as (th & Hhandler & Hsafe_handler).
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler
    board _ _ _ _ _ _) Hupdate) as Hupdate_wrapped.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler
    board _ _ _ _ _ _) Hbody) as Hbody_wrapped.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler
    board _ _ _ _ _ _) Hhandler) as Hhandler_wrapped.
  destruct (sail_macro_active_trap_from_handler (sail_scalar_physical_effects board)
      0 false s mem irq mem body mem handler_end mem ST.Machine
      (sync_instruction_context k pc) pc info ti tb th
      Hupdate_wrapped Hactive_irq Hbody_wrapped Hhandler_wrapped Hafter Hno_trigger)
    as (trace & Hwrapped).
  assert (Hmacro : sail_macro_step (sail_scalar_physical_effects board) 0 false
      (fun _ => true) s mem false
      (tick_clock_state (interrupt_try_step_state handler_end)) mem trace).
  { unfold sail_macro_step in *.
    exact (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler
      board _ _ _ _ _ _) Hwrapped). }
  pose proof (sail_scalar_macro_nonretiring_from_handler_slot16_safe_trace board
    0 false s mem irq body mem handler_end mem
    (ST.Step_Execute
      (ST.Trap (ST.Machine, sync_instruction_context k pc, pc), info))
    (ST.Defs.bind (Sail.transform_exception_context (sync_instruction_context k pc) info)
      (fun ctx' => ST.Defs.bind (Sail.exception_handler ST.Machine ctx' pc) Sail.set_next_pc))
    ti tb th (tick_clock_state (interrupt_try_step_state handler_end)) mem trace
    Hupdate Hactive_irq Hkind Hbody Hhandler Hafter Hno_trigger Hsafe_update Hsafe_body
    Hsafe_handler Hmacro) as Hsafe_macro.
  exists trace. exact (conj Hmacro Hsafe_macro).
Qed.

Local Lemma reset_sync_active_body board mem sampled k td treenter tf te :
  let pc := sail_pc sampled in
  let body := put_sail_nextpc sampled (@add_vec_int 64 pc 4) in
  let info := active_base_instruction_info sampled (sync_instruction_word k)
    (sync_instruction_ast k) false in
  let handle := sail_scalar_physical_effects board in
  ST.register_lookup sail_priv_reg sampled = ST.Machine ->
  sail_run handle (Sail.dispatchInterrupt ST.Machine) (sampled, mem) None (sampled, mem) td ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
    (sampled, mem) false (sampled, mem) treenter ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base (sync_instruction_word k))
    (sampled, mem) tf ->
  sail_run handle (Sail.ext_decode (sync_instruction_word k)) (sampled, mem)
    (sync_instruction_ast k) (sampled, mem) [] ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) sampled = ('b"0") ->
  sail_run handle (Sail.execute (sync_instruction_ast k)) (body, mem)
    (ST.Trap (ST.Machine, sync_instruction_context k pc, pc)) (body, mem) te ->
  Forall scalar_pmp_slot16_event_safe td ->
  Forall scalar_pmp_slot16_event_safe tf ->
  Forall scalar_pmp_slot16_event_safe te ->
  exists tb, sail_run handle (Sail.run_hart_active 0) (sampled, mem)
    (ST.Step_Execute (ST.Trap (ST.Machine, sync_instruction_context k pc, pc), info))
    (body, mem) tb /\ Forall scalar_pmp_slot16_event_safe tb.
Proof.
  intros pc body info handle Hpriv_sampled Hdispatch Hreenter Hfetch Hdecode Help
    Hexecute Hsafe_dispatch Hsafe_fetch Hsafe_execute.
  exact (sail_run_hart_active_scalar_base_slot16_safe
      (sail_scalar_physical_effects board)
      ltac:(intros T e [regs memory]; reflexivity) ltac:(reflexivity) ltac:(reflexivity)
      sampled mem sampled mem sampled mem body mem 0 (sync_instruction_word k)
      (sync_instruction_ast k) false td treenter tf [] te
      (outcome := ST.Trap (ST.Machine, sync_instruction_context k pc, pc))
      ltac:(rewrite Hpriv_sampled; exact Hdispatch)
      ltac:(rewrite Hpriv_sampled; exact Hreenter)
      Hfetch Hdecode Help I Hexecute Hsafe_dispatch
      (sail_scalar_breakpoint_reentrance_slot16_safe_trace _ _ _ _ _ _ _ Hreenter)
      Hsafe_fetch ltac:(constructor) Hsafe_execute).
Qed.

Local Lemma reset_sync_sampled_pc board s mem irq ti h :
  R_hart h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt)
    (s, mem) tt (irq, mem) ti ->
  sail_pc (sample_retirement_state irq) = hart_pc h.
Proof.
  intros Hhart HS Hupdate.
  pose proof (sail_scalar_sample_after_update_mip_register_frame board s mem irq ti
    sail_pc_reg HS eq_refl eq_refl Hupdate) as Hframe.
  pose proof (R_hart_pc h s Hhart) as Horiginal.
  unfold R_pc, sail_pc in Horiginal.
  unfold sail_pc.
  exact (eq_trans Hframe (eq_sym Horiginal)).
Qed.

Theorem scalar_exact_board_reset_sync_round_with_handler
    `{FloatOps} ram disk sectors (k : MachineSyncInstruction)
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) = sync_instruction_word k) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state irq in
  let pc := sail_pc sampled in
  let body := put_sail_nextpc sampled (@add_vec_int 64 pc 4) in
  let info := active_base_instruction_info sampled (sync_instruction_word k)
    (sync_instruction_ast k) false in
  let core := sync_write_state body pc (Z_to_bv 6 (sync_instruction_cause k))
    (sync_instruction_tval k pc) in
  let handler_end := put_sail_nextpc core (Z_to_bv 64 0) in
  let txns := fetch32_txns ram (hart_pc h) in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  exists filled,
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) (board_to_platform_cfg board 0) irqs mtime h
      (HTrap false (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h)), HBus txns)
      (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled) false
        (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h))) /\
  exists trace,
    let final := tick_clock_state (interrupt_try_step_state handler_end) in
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false final mem trace /\
    Forall scalar_pmp_slot16_event_safe trace /\
    scalar_pmp_slot16_not_tor_locked final /\ pc = hart_pc h /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      0 false s mem false trace
      (HTrap false (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h))).
Proof.
  intros board sys h s mem irq sampled pc body info core handler_end.
  assert (Hnoncompressed : bv_extract 0 2 (sync_instruction_word k) = Z_to_bv 2 3)
    by (destruct k; apply bv_eq; vm_compute; reflexivity).
  destruct (scalar_exact_board_reset_sync_source_fetch_step ram disk sectors k Hword)
    as (filled & t_source_fetch & Hsource_fetch & Hsource_sail_fetch & Hsource_step).
  destruct (scalar_exact_board_reset_slot16_dispatch_phases ram disk sectors)
    as (ti & td & treenter & Hupdate & Hsafe_update & Hactive_irq & Htrigger_irq &
        Hdispatch & Hsafe_dispatch & Hreenter).
  destruct (scalar_exact_board_reset_aligned_fetch_safe_run ram disk sectors
      ltac:(rewrite <- sf_sail_word_agrees; apply sail_isRVC_ram_word_base;
        rewrite Hword; exact Hnoncompressed))
    as (tf & Hfetch & Hsafe_fetch).
  cbv zeta in Hfetch. rewrite Hword in Hfetch.
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors
    ltac:(lia)) as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (HS : @eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { abstract (rewrite (scalar_exact_board_boundary_misa _ _ _ _ Hboundary); reflexivity). }
  assert (Hpriv_sampled : ST.register_lookup sail_priv_reg sampled = ST.Machine).
  { abstract (unfold sampled;
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem irq ti
      sail_priv_reg HS eq_refl eq_refl Hupdate);
    exact (R_hart_privilege h s Hhart)). }
  assert (Hpriv_body : ST.register_lookup sail_priv_reg body = ST.Machine).
  { abstract (unfold body, put_sail_nextpc;
    rewrite register_lookup_set_other by (reflexivity); exact Hpriv_sampled). }
  assert (HS_body : @eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
  { abstract (unfold body, put_sail_nextpc, sampled;
    rewrite register_lookup_set_other by (reflexivity);
    exact (sail_scalar_sample_after_update_mip_preserves_misa board s mem irq ti HS Hupdate)). }
  assert (Hvec : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s)
      (Z_to_bv 64 (sync_instruction_cause k)) = Some (Z_to_bv 64 0)).
  { abstract (change (Sail.tvec_addr (ST.register_lookup (ST.R_bitvector_64 ST.mtvec) s)
      (Z_to_bv 64 (sync_instruction_cause k)) = Some (Z_to_bv 64 0));
    rewrite (R_mc_mtvec _ _ (R_hart_machine_csrs _ _ Hhart));
    destruct k; reflexivity). }

  assert (Hvec_body : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg body)
      (Z_to_bv 64 (sync_instruction_cause k)) = Some (Z_to_bv 64 0)).
  { abstract (unfold body, put_sail_nextpc, sampled, irq;
    rewrite register_lookup_set_other by (reflexivity);
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem
      (sail_mip_before_callback s) ti sail_mtvec_reg HS eq_refl eq_refl Hupdate);
    exact Hvec). }
  pose proof (sail_decode_sync_instruction_slot16_safe_run sampled k) as Hdecode_reg.
  pose proof (scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hdecode_reg) as Hdecode.
  destruct (sail_execute_sync_instruction_slot16_safe_run body k Hpriv_body)
    as (te & Hexecute_reg & Hsafe_execute).
  pose proof (scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexecute_reg) as Hexecute.
  assert (Hbodypc : sail_pc body = pc).
  { abstract (unfold body, pc; apply sail_pc_put_nextpc). }
  rewrite Hbodypc in Hexecute.
  assert (Help : ST.register_lookup (ST.R_bitvector_1 ST.elp) sampled = ('b"0")).
  { abstract (unfold sampled;
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem irq ti
      (ST.R_bitvector_1 ST.elp) HS eq_refl eq_refl Hupdate);
    exact (R_hart_no_landing_pad h s Hhart)). }
  pose proof (reset_sync_active_body board mem sampled k td treenter tf te
    Hpriv_sampled Hdispatch Hreenter Hfetch Hdecode Help Hexecute Hsafe_dispatch
    Hsafe_fetch Hsafe_execute) as Hbody.
  destruct Hbody as (tb & Hbody & Hsafe_body).
  assert (Hafter : ST.register_lookup SailPostlude.sail_hart_state_reg handler_end = ST.HART_ACTIVE tt).
  { abstract (unfold handler_end, put_sail_nextpc; rewrite register_lookup_set_other by (reflexivity);
    unfold core;
    rewrite sync_write_state_frame by (intro Hneq; discriminate);
    unfold body, put_sail_nextpc; rewrite register_lookup_set_other by (reflexivity);
    unfold sampled; rewrite sample_retirement_lookup_other by (reflexivity); exact Hactive_irq). }
  assert (Hno_trigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg handler_end = None).
  { abstract (unfold handler_end, put_sail_nextpc; rewrite register_lookup_set_other by (reflexivity);
    unfold core;
    rewrite sync_write_state_frame by (intro Hneq; discriminate);
    unfold body, put_sail_nextpc; rewrite register_lookup_set_other by (reflexivity);
    unfold sampled; rewrite sample_retirement_lookup_other by (reflexivity); exact Htrigger_irq). }
  destruct (reset_sync_macro_safe board mem s irq body handler_end k pc info
      ti tb (Z_to_bv 64 0) eq_refl Hupdate Hactive_irq Hbody Hafter Hno_trigger
      Hpriv_body HS_body Hvec_body Hsafe_update Hsafe_body)
    as (trace & Hmacro & Hsafe_macro).
  exists filled. split; [exact Hsource_step|].
  exists trace. split; [exact Hmacro|].
  split; [exact Hsafe_macro|].
  split.
  - abstract (exact (sail_scalar_trace_preserves_pmp_slot16 _ _ _ _ _ _ _ Hmacro Hsafe_macro
      (scalar_pmp_slot16_not_tor_locked_exact_board_reset 0x80000000))).
  - pose proof (reset_sync_sampled_pc board s mem irq ti h Hhart HS Hupdate) as Hpc.
    split; [exact Hpc|].
    exact (reset_sync_round_observes board s mem irq body
      (tick_clock_state (interrupt_try_step_state handler_end)) k pc (hart_pc h)
      info ti tb trace Hpc Hupdate Hactive_irq Hbody Hmacro).
Qed.
