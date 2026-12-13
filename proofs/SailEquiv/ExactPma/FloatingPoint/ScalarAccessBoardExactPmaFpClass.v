(** * FCLASS.S and FCLASS.D retirement at the exact-PMA board boundary *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull SailIrqUpdate ActiveOpImm ScalarAccessActiveLoad
  ScalarAccessPmaRangeComposition XRegBridge MacroSchedule ICacheBoundary SeqMacroOutcome
  BoundaryOutcomeAgreement ScalarAccessFpClassEncoding ScalarAccessFpClassDecode ScalarAccessFpClassState
  ScalarAccessFpSignState ScalarAccessFpCompareState
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaIntWrite ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_fp_class_value fmt h rs1 : word64 :=
  match fmt with
  | Fp32 => eval_fclass32 (unbox_f32 (read_freg h rs1))
  | Fp64 => eval_fclass64 (read_freg h rs1)
  end.

Local Lemma scalar_exact_fp_class_eval `{FloatOps} h fmt rd rs1 tlb ic :
  eval_fp_to_int_instr (set_icache (set_tlb h tlb) ic) (I_FClass fmt rd rs1) =
  Some (fflag_NONE, scalar_exact_fp_class_value fmt h rs1).
Proof. destruct fmt; reflexivity. Qed.

Local Lemma scalar_exact_fp_class_xwrite h rd value :
  scalar_fp_compare_source_body h rd value fflag_NONE = write_xreg h rd value.
Proof.
  unfold scalar_fp_compare_source_body. rewrite scalar_fp_accrue_none.
  destruct h. unfold write_xreg, set_csr.
  destruct (bool_decide (bv_unsigned rd = 0)); reflexivity.
Qed.

Theorem scalar_exact_board_fp_class_from_matched_fetch_with_controls `{FloatOps}
    sys h s step_no (fmt : FpWidth) (rd : reg_id) (rs1 : freg_id) tlb ic txns fetched t_fetch :
  let raw := encode_fp_class fmt rd rs1 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let value := scalar_exact_fp_class_value fmt h rs1 in
  let retired := retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd value)
    (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) h_final (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true)
      s (board_memory sys) false final (board_memory sys) trace /\
    sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros raw irqs mtime sampled value retired h_final sys_final
    Hboundary Hwait Hnone Hfs Hmatch Htrace.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  unfold raw in Hsource. rewrite vm_decode_fp_class in Hsource.
  apply (scalar_exact_board_int_write_from_related_fetch_with_controls 0x80000000 sys h s step_no 4 raw
    (I_FClass fmt rd rs1) (scalar_fp_class_sail_instr fmt rd rs1) (ST.F_Base raw)
    rd value tlb ic txns Hboundary Hwait Hnone); [| | | |exact Htrace].
  - intros _ _ _ _. split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, t_fetch. exact (conj Hfetch (conj Hcache Hframe)).
  - intros sampled_regs addressed result td tf te Hrelated _ Hmf Hlanding Hdispatch Hgenerated Hexec.
    assert (HF :
      @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg addressed)) ('b"1") = true).
    { change (@eq_vec 1 (Sail._get_Misa_F (ST.register_lookup sail_r_misa addressed)) ('b"1") = true).
      rewrite Hmf, Hmisa. reflexivity. }
    assert (HD :
      @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg addressed)) ('b"1") = true).
    { change (@eq_vec 1 (Sail._get_Misa_D (ST.register_lookup sail_r_misa addressed)) ('b"1") = true).
      rewrite Hmf, Hmisa. reflexivity. }
    destruct (sail_decode_fp_class_agrees reject_effects h addressed fmt rd rs1
      Hrelated Hfs HF (fun _ => HD)) as (tdecode & Hdecode_regs).
    pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board (board_memory sys) _ _ _ _ _ _ Hdecode_regs) as Hdecode.
    assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg sampled_regs))
      (sampled_regs, board_memory sys) false (sampled_regs, board_memory sys) []).
    { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
    destruct (sail_run_hart_active_scalar_base handle
      ltac:(intros T e [regs memory]; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity)
      sampled_regs (board_memory sys) addressed (board_memory sys) addressed (board_memory sys)
      result (board_memory sys) step_no raw (scalar_fp_class_sail_instr fmt rd rs1)
      false td [] tf tdecode te (outcome := Sail.RETIRE_SUCCESS)
      Hdispatch Hreenter Hgenerated Hdecode Hlanding I Hexec) as (trace & Hrun).
    exists (active_base_instruction_info sampled_regs raw (scalar_fp_class_sail_instr fmt rd rs1) false),
      trace. exact Hrun.
  - intros body Hbody.
    destruct (sail_scalar_fp_class_body_agrees reject_effects (set_icache (set_tlb h tlb) ic)
      body fmt rd rs1 Hbody) as (actual & trace & Heval & Hexecute & _).
    rewrite (@scalar_exact_fp_class_eval SailFloatOps h fmt rd rs1 tlb ic) in Heval.
    inversion Heval; subst actual.
    unfold scalar_fp_compare_sail_body in Hexecute. rewrite scalar_sail_fp_accrue_none in Hexecute.
    now exists trace.
  - intro Hf. unfold retired.
    pose proof (scalar_fp_class_source_retires cfg irqs mtime h raw fmt rd rs1 tlb ic txns
      fflag_NONE value Hwait Hnone Hfs Hf (scalar_exact_fp_class_eval h fmt rd rs1 tlb ic)) as Hstep.
    rewrite scalar_exact_fp_class_xwrite in Hstep. exact Hstep.
Qed.

Theorem scalar_exact_board_fp_class_from_matched_fetch `{FloatOps}
    sys h s step_no (fmt : FpWidth) (rd : reg_id) (rs1 : freg_id) tlb ic txns fetched t_fetch :
  let raw := encode_fp_class fmt rd rs1 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let value := scalar_exact_fp_class_value fmt h rs1 in
  let retired := retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd value)
    (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) h_final (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true)
      s (board_memory sys) false final (board_memory sys) trace /\
    sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final.
Proof.
  cbv zeta.
  intros Hboundary Hwait Hnone Hfs Hmatch Htrace.
  destruct (scalar_exact_board_fp_class_from_matched_fetch_with_controls
    sys h s step_no fmt rd rs1 tlb ic txns fetched t_fetch Hboundary Hwait Hnone Hfs Hmatch Htrace)
    as (final & trace & Hsource_step & Hmacro & Houtcome & Hclocked & Hexact & _).
  exists final, trace. exact (conj Hsource_step (conj Hmacro (conj Houtcome (conj Hclocked Hexact)))).
Qed.

Definition scalar_exact_board_fp_class_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  negb (bool_decide (bv_unsigned
    (bv_extract 13 2 (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists fmt rd rs1 fetched trace,
    sail_run handle (Sail.fetch tt)
      (sampled, mem) (ST.F_Base (encode_fp_class fmt rd rs1)) (fetched, mem) trace).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_fp_class_round i sys h s :
  related sys h s ->
  scalar_exact_board_fp_class_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hfs & Hdispatch & fmt & rd & rs1 & fetched & t_fetch & Hactual).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hwait : hart_wait h = false) by exact (proj2 (proj2 (R_hart_wait h s Hhart)) Hactive).
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s (encode_fp_class fmt rd rs1)
    fetched t_fetch Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & Hicache).
  destruct (scalar_exact_board_fp_class_from_matched_fetch sys h s (input_step_no i)
    fmt rd rs1 tlb ic txns fetched t_fetch Hboundary Hwait Hnone Hfs Hmatch Htrace)
    as (final & trace & _ & Hrun & _ & Hclocked & Hexact).
  set (h' := set_sbuf (retire_to
    (write_xreg (set_icache (set_tlb h tlb) ic) rd (scalar_exact_fp_class_value fmt h rs1))
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  destruct Hclocked as [[Hsource _ _] _].
  exists sys', h', final, trace. split; [exact Hsource|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache.
Qed.

End Replay.
