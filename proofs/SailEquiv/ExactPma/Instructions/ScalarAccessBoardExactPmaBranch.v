(** * Exact-PMA retirement and replay of conditional branches *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv
  IrqEquivUpdateFull IrqEquivTimerProfile PCBridge FenceEquiv
  SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule ICacheBoundary JumpAlignment
  ExecEquiv_Branch DecodeEquiv_Branch UpperBranchComposition
  ScalarAccessBoardBranch ScalarAccessBoardIntWrite ScalarAccessPmaRangeComposition
  ScalarAccessDirectTranslationCache ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaJump
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardInitialBare ScalarAccessBoardReachableProfile
  ScalarAccessBoardReachableFetch BoardCurrentPcAlignment
  ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require ActualResetRHart SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_branch_from_matched_fetch_with_controls `{FloatOps}
    ram_size sys h s step_no (op : ST.bop) (imm12 : bv 12) (rs1 rs2 : reg_id) tlb ic txns :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let raw := encode_branch op imm12 rs1 rs2 in
  let imm := bv_concat 13 imm12 (Z_to_bv 1 0) in
  let taken := branch_taken h op rs1 rs2 in
  let redirect := if taken then Some (branch_target h imm) else None in
  let next_pc := match redirect with
    | Some target => target
    | None => bv_add_Z (hart_pc h) 4
    end in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_final := set_sbuf (retire_to h_read next_pc) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus txns ram ram ->
  (exists fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    R_scalar_direct_translation_cache tlb fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary ram_size sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime ram mem handle bus sampled raw imm taken redirect next_pc h_read h_final sys_final
    Hboundary Hwait Hnone Hsource Hbus Hfetch Htrace.
  pose proof (scalar_exact_board_boundary_misa sys h s ram_size Hboundary) as Hmisa.
  set (sail_insn := ST.BTYPE (imm, ST.Regidx rs2, ST.Regidx rs1, op)).
  assert (Hdecode : forall fetched,
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched sail_insn fetched trace).
  { intros fetched _. exists []. unfold raw, sail_insn, imm.
    rewrite sail_decode_branch. constructor. }
  refine (scalar_exact_board_optional_redirect_write_from_fetch_with_controls ram_size sys h s step_no 4 raw
    (I_Branch (vm_bop op) rs1 rs2 (sext64 imm)) sail_insn (ST.F_Base raw)
    (Z_to_bv 5 0) (Z_to_bv 64 0) redirect tlb ic txns Hboundary Hwait Hnone
    _ _ _ _ Htrace).
  - intros _ _ _ _. unfold raw, imm in *. rewrite vm_decode_branch in Hsource.
    exact (conj Hsource (conj Hbus Hfetch)).
  - intros ss fetched result td tf te _ Hdecode_misa Hlanding Hdispatch Hgenerated Hexec.
    exact (scalar_sail_base_write_active board mem s ss fetched result step_no raw sail_insn td tf te
      Hdecode Hdecode_misa Hlanding Hdispatch Hgenerated Hexec).
  - intros body Hrel Hfall Hbody_misa Heven.
    assert (HC : sail_misa_c_enabled body).
    { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa body) = Z_to_bv 1 1).
      rewrite Hbody_misa, Hmisa. apply bv_eq. reflexivity. }
    assert (Htarget : branch_taken h_read op rs1 rs2 = true ->
      aligned_jump (branch_target h_read imm) \/
      @access_vec_dec 64 (branch_target h_read imm) 0 = Z_to_bv 1 0 /\ sail_misa_c_enabled body).
    { intros _. right. split; [|exact HC].
      change (@access_vec_dec 64 (branch_target h imm) 0 = Z_to_bv 1 0).
      exact (ScalarAccessBoardBranch.scalar_branch_target_even h imm12 Heven). }
    destruct (ScalarAccessBoardBranch.scalar_execute_branch_exact h_read body imm rs1 rs2 op Hrel Hfall Htarget)
      as (tr & Hexec).
    exists tr. apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
    change (sail_run (with_registers reject_effects)
      (Sail.execute_BTYPE imm (ST.Regidx rs2) (ST.Regidx rs1) op) body Sail.RETIRE_SUCCESS
      (match redirect with Some pc => put_sail_nextpc body pc | None => body end) tr).
    unfold redirect. change (branch_taken h_read op rs1 rs2) with taken in Hexec.
    change (branch_target h_read imm) with (branch_target h imm) in Hexec.
    destruct taken; exact Hexec.
  - intro Hfetch_instr.
    assert (Hnext : (match redirect with Some pc => pc | None => bv_add_Z (hart_pc h) 4 end) =
      if taken then branch_target h imm else bv_add_Z (hart_pc h) 4).
    { unfold redirect. now destruct taken. }
    change (hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
      (retire_to h_read (match redirect with Some pc => pc | None => bv_add_Z (hart_pc h) 4 end))).
    rewrite Hnext. eapply StepUsing_Branch; [exact Hwait|exact Hnone|exact Hfetch_instr].
Qed.

Theorem scalar_exact_board_branch_from_matched_fetch `{FloatOps}
    ram_size sys h s step_no (op : ST.bop) (imm12 : bv 12) (rs1 rs2 : reg_id) tlb ic txns :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let raw := encode_branch op imm12 rs1 rs2 in
  let imm := bv_concat 13 imm12 (Z_to_bv 1 0) in
  let taken := branch_taken h op rs1 rs2 in
  let redirect := if taken then Some (branch_target h imm) else None in
  let next_pc := match redirect with
    | Some target => target
    | None => bv_add_Z (hart_pc h) 4
    end in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_final := set_sbuf (retire_to h_read next_pc) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus txns ram ram ->
  (exists fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    R_scalar_direct_translation_cache tlb fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary ram_size sys_final h_final final.
Proof.
  intros board cfg irqs mtime ram mem handle bus sampled raw imm taken redirect next_pc h_read h_final sys_final
    Hboundary Hwait Hnone Hsource Hbus Hfetch Htrace.
  destruct (scalar_exact_board_branch_from_matched_fetch_with_controls
    ram_size sys h s step_no op imm12 rs1 rs2 tlb ic txns
    Hboundary Hwait Hnone Hsource Hbus Hfetch Htrace)
    as (final & trace & Hmain & Hmacro & Houtcome & Hclocked & Hexact & _).
  exists final, trace.
  exact (conj Hmain (conj Hmacro (conj Houtcome (conj Hclocked Hexact)))).
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_branch_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists op imm12 rs1 rs2 fetched trace,
    sail_run handle (Sail.fetch tt)
      (sampled, mem) (ST.F_Base (encode_branch op imm12 rs1 rs2)) (fetched, mem) trace).

Theorem scalar_exact_board_branch_round `{FloatOps} initial_ram disk sectors i sys h s :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_branch_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hdispatch & op & imm12 & rs1 & rs2 & actual_fetched & actual_trace & Hactual).
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hlookup.
  assert (Hwait : hart_wait h = false).
  { exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive). }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  pose proof Hreach as Hprofile. unfold scalar_board_reset_sys in Hprofile.
  destruct (reachable_scalar_board_hart_profile 0x80000000 ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys h Hprofile Hlookup) as (_ & Hpaging & Hsatp & _ & Hpmp).
  destruct (reachable_board_current_pc_bit0_clear board ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys eq_refl Hprofile) as [_ Hpc].
  pose proof (scalar_pc_half_alignment_of_bit0_clear (hart_pc h) (Hpc 0%nat h Hlookup)) as Haligned.
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hpmp Hcoherent Haligned)
    as (txns & source & result & tlb & fetched & canonical & Htrace & Hmatch).
  unfold scalar_exact_board_fetch_match in Hmatch.
  destruct Hmatch as (Hsource & Hbus & Hagree & Hcanonical & _ & Hfetched_cache & Hframe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcanonical Hactual) as (Hresult & _ & _).
  rewrite Hresult in Hagree, Hcanonical. inversion Hagree; subst.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 (encode_branch op imm12 rs1 rs2) _ tlb ic (sys_ram sys) ltac:(lia)
    Hcoherent Hsource Hbus) as [Hicache _].
  destruct (scalar_exact_board_branch_from_matched_fetch 0x80000000 sys h s (input_step_no i)
    op imm12 rs1 rs2 tlb ic txns Hboundary Hwait Hnone Hsource Hbus
    (ex_intro _ fetched (ex_intro _ canonical (conj Hcanonical (conj Hfetched_cache Hframe))))
    Htrace) as (final & trace & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
  set (redirect := if branch_taken h op rs1 rs2 then
    Some (branch_target h (bv_concat 13 imm12 (Z_to_bv 1 0))) else None).
  set (next_pc := match redirect with Some pc => pc | None => bv_add_Z (hart_pc h) 4 end).
  set (h' := set_sbuf (retire_to (set_icache (set_tlb h tlb) ic) next_pc) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    exact Hicache.
Qed.
