(** * Board macro for a matched compressed C.NOP fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailEarlyReturn MemComposition ClockBridge PCBridge JumpAlignment FenceEquiv
  BoundaryOutcomeAgreement HartStateEquiv IrqEquivTimerProfile IrqEquivUpdateFull
  SeqMacroOutcome
  SailBoardInputs ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardIntWrite
  SailIrqUpdate
  ScalarAccessBoardCachePostlude ScalarAccessBoardTranslationProfile
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessDirectTranslationCache ScalarAccessUpdateMip SailIrqUpdate
  ScalarAccessPmaRangeComposition
  ScalarAccessMacroObservation XRegBridge RvcDecode RvcComposition.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

(** The canonical compressed encoding and decoded base-ISA observation are
    shared with [RvcComposition]. *)
Definition scalar_board_c_nop_half : word16 := c_nop_half.
Definition scalar_board_c_nop_imm : bv 6 := c_nop_imm.
Definition scalar_board_c_nop_vm_instr : Instr := c_nop_vm_instr.

Local Lemma scalar_cnop_pending_trigger_disabled p :
  Sail.find_highest_priority_pending_trigger p = ST.returnM None.
Proof.
  unfold Sail.find_highest_priority_pending_trigger.
  rewrite SailPostlude.sail_sdtrig_disabled. reflexivity.
Qed.

Local Lemma scalar_cnop_memory_trigger_disabled p payload gva :
  Sail.match_memory_trigger_before p payload gva = ST.returnM None.
Proof.
  unfold Sail.match_memory_trigger_before.
  rewrite SailPostlude.sail_sdtrig_disabled. reflexivity.
Qed.

Local Ltac scalar_cnop_no_extra :=
  intros T e st; destruct st as [registers memory]; reflexivity.

Local Ltac scalar_cnop_active_step H :=
  eapply run_lift_then_catch; [scalar_cnop_no_extra | exact H | cbn beta iota zeta].

Local Ltac scalar_cnop_active_reg :=
  eapply run_lift_then_catch; [scalar_cnop_no_extra |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

(** Actual generated compressed C.NOP branch under the scalar physical board
    handler. This is the RVC active shell with its ExecuteAs tail replaced by
    the C.NOP RETIRE_SUCCESS body. *)
Lemma scalar_board_run_hart_active_c_nop board mem sampled fetched step_no
    t_irq t_reenter t_fetch :
  sail_misa_c_enabled fetched ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_irq ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) t_reenter ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
    (sampled, mem) (ST.F_RVC c_nop_half) (fetched, mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.run_hart_active step_no) (sampled, mem)
    (ST.Step_Execute (ST.Retire_Success tt,
      active_c_nop_instruction_info sampled false))
    (active_c_nop_body_state fetched, mem) tr.
Proof.
  intros Hc Hirq Hreenter Hfetch Help.
  destruct (sail_decode_c_nop_runs reject_effects fetched c_nop_half c_nop_imm
    Hc rvc_fields_c_nop) as [td Hd].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hd) as Hdec.
  destruct (sail_zca_check_runs reject_effects fetched Hc) as [tz Hz].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hz) as Hzca.
  set (s_pc := active_c_nop_body_state fetched).
  assert (Hlanding : exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.is_landing_pad_expected tt) (fetched, mem) false (fetched, mem) tr).
  { eexists. unfold Sail.is_landing_pad_expected.
    econstructor; [reflexivity |]. cbn beta. rewrite Help. constructor. }
  destruct Hlanding as [tlp Hlp].
  assert (Hexec : exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (ST.C_NOP c_nop_imm)) (s_pc, mem)
    Sail.RETIRE_SUCCESS (s_pc, mem) tr).
  { destruct (sail_execute_c_nop_body reject_effects s_pc c_nop_imm) as [te He].
    exists te. exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board mem _ _ _ _ _ _ He). }
  destruct Hexec as [te He].
  unfold Sail.run_hart_active. eexists.
  scalar_cnop_active_reg.
  rewrite scalar_cnop_pending_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  scalar_cnop_active_reg. scalar_cnop_active_step Hirq.
  try rewrite mr_seq_return.
  scalar_cnop_active_reg. scalar_cnop_active_reg. unfold Sail.inVirtualPrivilege.
  scalar_cnop_active_reg.
  rewrite scalar_cnop_memory_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  scalar_cnop_active_reg. scalar_cnop_active_step Hreenter.
  scalar_cnop_active_step Hfetch.
  cbn [Sail.ext_fetch_hook Sail.sail_instr_announce Sail.fetch_callback].
  scalar_cnop_active_reg. scalar_cnop_active_reg. scalar_cnop_active_reg.
  unfold Sail.inVirtualPrivilege. scalar_cnop_active_reg.
  rewrite scalar_cnop_memory_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  scalar_cnop_active_step Hdec.
  cbn [Sail.get_config_print_instr]. repeat rewrite mr_seq_return.
  scalar_cnop_active_step Hlp.
  cbn beta iota zeta. scalar_cnop_active_step Hzca.
  cbn beta iota zeta. scalar_cnop_active_reg.
  eapply run_lift_then_catch2; [scalar_cnop_no_extra | |].
  { econstructor; [reflexivity | constructor]. }
  cbn beta iota zeta. scalar_cnop_active_step He. constructor.
Qed.

Lemma scalar_board_c_nop_decodes :
  decode16 scalar_board_c_nop_half = Some scalar_board_c_nop_vm_instr.
Proof.
  unfold scalar_board_c_nop_half, scalar_board_c_nop_vm_instr,
    c_nop_half, c_nop_imm, c_nop_vm_instr.
  vm_compute. reflexivity.
Qed.

Lemma scalar_board_c_nop_sail_write_is_identity s :
  sail_xwrite s rvc_x0 (Z_to_bv 64 0) = s.
Proof.
  unfold sail_xwrite.
  assert (Hnone : sail_xreg rvc_x0 = None).
  { apply (proj2 (sail_xreg_none rvc_x0)). vm_compute; reflexivity. }
  now rewrite Hnone.
Qed.

(** A C.NOP board macro from a matching source/Sail compressed fetch and the
    actual generated active-step result. The fetch premise is deliberately
    polymorphic in its derivation, so callers may discharge it from either a
    Bare or translated direct-fetch bridge. *)
Theorem scalar_sail_board_c_nop_macro_from_fetch `{FloatOps}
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
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_write := write_xreg h_read rvc_x0 (Z_to_bv 64 0) in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) 2) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_misa_c_enabled s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns
      (FetchOk 2 (BitOps.zext32 scalar_board_c_nop_half)
        (Some scalar_board_c_nop_vm_instr) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run handle (Sail.fetch tt) (sampled, mem)
        (ST.F_RVC scalar_board_c_nop_half) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg ->
        ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  (forall body, R_xregs h body ->
    exists trace, sail_run (with_registers reject_effects)
      (Sail.execute (ST.C_NOP scalar_board_c_nop_imm)) body
      Sail.RETIRE_SUCCESS (sail_xwrite body rvc_x0 (Z_to_bv 64 0)) trace) ->
  (fetch_instr_direct cfg h txns
      (FetchOk 2 (BitOps.zext32 scalar_board_c_nop_half)
        (Some scalar_board_c_nop_vm_instr) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome ev => (outcome, ev)) cfg irqs mtime h (HRetired, HBus txns) retired) ->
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
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus h_read h_write
    retired h_final sys_final Hboundary HS HC Hwait Hnone Hfetch Hexecute
    Hsource_step Htrace_success Hcy Hir.
  assert (Hactive : forall sampled fetched result td tf te,
    (forall r, r <> sail_tlb_reg ->
      ST.register_lookup r fetched = ST.register_lookup r sampled) ->
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
    sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) td ->
    sail_run handle (Sail.fetch tt) (sampled, mem)
      (ST.F_RVC scalar_board_c_nop_half) (fetched, mem) tf ->
    sail_run handle (Sail.execute (ST.C_NOP scalar_board_c_nop_imm))
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2), mem)
      Sail.RETIRE_SUCCESS (result, mem) te ->
    exists info tr, sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem) (ST.Step_Execute (ST.Retire_Success tt, info))
      (result, mem) tr).
  { intros sampled fetched result td tf te Hframe Hmisa Help Hdispatch Hfetch_run Hexec.
    assert (HC_fetch : sail_misa_c_enabled fetched).
    { unfold sail_r_misa in Hmisa. unfold sail_misa_c_enabled, SailPostlude.sail_misa_reg in *.
      now rewrite Hmisa. }
    assert (Hreenter : sail_run handle
      (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) false (sampled, mem) []).
    { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
    destruct (scalar_board_run_hart_active_c_nop board mem sampled fetched step_no
      td [] tf HC_fetch Hdispatch Hreenter Hfetch_run Help) as (tr & Hactive_run).
    set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2)).
    destruct (sail_execute_c_nop_body reject_effects body scalar_board_c_nop_imm)
      as (te' & Hexec_regs).
    pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board mem _ _ _ _ _ _ Hexec_regs) as Hexec_body.
    pose proof (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexec Hexec_body)
      as (_ & Hstate & _).
    inversion Hstate; subst.
    exists (active_c_nop_instruction_info sampled false), tr.
    exact Hactive_run. }
  assert (Hexecute_cnop : forall body, R_xregs h body ->
    exists trace, sail_run (with_registers reject_effects)
      (Sail.execute (ST.C_NOP scalar_board_c_nop_imm)) body
      Sail.RETIRE_SUCCESS (sail_xwrite body rvc_x0 (Z_to_bv 64 0)) trace).
  { intros body _. destruct (sail_execute_c_nop_body reject_effects body scalar_board_c_nop_imm)
      as (trace & Hrun). exists trace.
    rewrite scalar_board_c_nop_sail_write_is_identity. exact Hrun. }
  eapply (scalar_sail_board_int_write_macro_from_fetch ram_size sys h s step_no 2
    (BitOps.zext32 scalar_board_c_nop_half) scalar_board_c_nop_vm_instr
    (ST.C_NOP scalar_board_c_nop_imm) (ST.F_RVC scalar_board_c_nop_half)
    rvc_x0 (Z_to_bv 64 0) tlb' ic txns Hboundary HS Hwait Hnone
    Hfetch Hactive Hexecute_cnop Hsource_step Htrace_success Hcy Hir).
Qed.
