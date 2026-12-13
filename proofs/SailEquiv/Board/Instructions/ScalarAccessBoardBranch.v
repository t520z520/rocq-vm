(** * Conditional branches retire after a matched base fetch on the Sail board *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv XRegBridge IrqEquivActive
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge FenceEquiv LrScEquiv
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
  ExecEquiv_Branch DecodeEquiv_Branch UpperBranchComposition
  HalfwordBranchComposition JumpAlignment Bitfield.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

(** A successful base fetch starts at an even PC. The encoded immediate
    forces its own low bit to zero, including after sign extension. *)
Local Lemma scalar_branch_target_even h (imm12 : bv 12) :
  bv_bit (hart_pc h) 0 = false ->
  @access_vec_dec 64 (branch_target h (bv_concat 13 imm12 (Z_to_bv 1 0))) 0 =
    Z_to_bv 1 0.
Proof.
  intro Hpc.
  assert (Hpc' : bv_wrap 1 (bv_unsigned (hart_pc h)) = 0).
  { change (bv_unsigned (hart_pc h) mod 2 = 0).
    change (Z.testbit (bv_unsigned (hart_pc h)) 0 = false) in Hpc.
    rewrite <- (Z.mod_pow2_bits_low (bv_unsigned (hart_pc h)) 1 0) in Hpc by lia.
    change (Z.testbit (bv_unsigned (hart_pc h) mod 2) 0 = false) in Hpc.
    pose proof (Z.mod_pos_bound (bv_unsigned (hart_pc h)) 2 ltac:(lia)) as Hbound.
    destruct (Z.eq_dec (bv_unsigned (hart_pc h) mod 2) 0) as [Hzero|Hnonzero].
    - exact Hzero.
    - assert (Hone : bv_unsigned (hart_pc h) mod 2 = 1) by lia.
      rewrite Hone in Hpc. discriminate. }
  set (imm := bv_concat 13 imm12 (Z_to_bv 1 0)).
  assert (Himm : bv_wrap 1 (bv_unsigned imm) = 0).
  { unfold imm. rewrite (concat_unsigned_add 12 1).
    change ((bv_unsigned imm12 * 2 + 0) mod 2 = 0).
    rewrite Z.add_0_r. apply Z.mod_mul. lia. }
  assert (Hsigned : bv_wrap 1 (bv_signed imm) = 0).
  { unfold bv_signed, bv_swrap.
    rewrite <- (bv_wrap_sub_idemp_l 1).
    rewrite (bv_wrap_bv_wrap 1 13) by lia.
    rewrite bv_wrap_sub_idemp_l, Z.add_simpl_r. exact Himm. }
  change (bv_extract 0 1 (branch_target h imm) = Z_to_bv 1 0).
  unfold branch_target, sext64.
  apply bv_eq. rewrite bv_extract_0_unsigned, bv_add_unsigned.
  rewrite (bv_wrap_bv_wrap 1 64) by lia.
  rewrite bv_sign_extend_unsigned.
  rewrite <- (bv_wrap_add_idemp 1).
  rewrite (bv_wrap_bv_wrap 1 64) by lia.
  now rewrite Hpc', Hsigned.
Qed.

Local Lemma scalar_fetch_base_even cfg h txns raw decoded tlb ic :
  fetch_instr_direct cfg h txns (FetchOk 4 raw decoded tlb ic) ->
  bv_bit (hart_pc h) 0 = false.
Proof. inversion 1; assumption. Qed.

Local Lemma scalar_execute_branch_exact h s (imm : bv 13) (rs1 rs2 : reg_id) op :
  let taken := branch_taken h op rs1 rs2 in
  let dst := branch_target h imm in
  R_hart h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) 4 ->
  (taken = true -> aligned_jump dst \/
    @access_vec_dec 64 dst 0 = Z_to_bv 1 0 /\ sail_misa_c_enabled s) ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.execute_BTYPE imm (ST.Regidx rs2) (ST.Regidx rs1) op)
    s Sail.RETIRE_SUCCESS (if taken then put_sail_nextpc s dst else s) tr.
Proof.
  intros taken dst Hstate Hfall Hsafe.
  pose proof (R_hart_pc _ _ Hstate) as Hpc.
  pose proof (R_hart_xregs _ _ Hstate) as Hregs.
  unfold taken in *. destruct (branch_taken h op rs1 rs2) eqn:Htaken.
  - destruct (Hsafe eq_refl) as [Haligned | [Heven Hc]].
    + destruct (execute_branch_exact reject_effects h s imm rs1 rs2 op 4
        Hpc Hregs Hfall (fun _ => Haligned)) as (tr & Hrun).
      exists tr. now rewrite Htaken in Hrun.
    + destruct (execute_branch_halfword_exact reject_effects h s imm rs1 rs2 op 4
        ltac:(intros; reflexivity) Hpc Hregs Hfall (fun _ => Heven) (fun _ => Hc)) as (tr & Hrun).
      exists tr. now rewrite Htaken in Hrun.
  - assert (Himpossible : branch_taken h op rs1 rs2 = true -> aligned_jump dst).
    { rewrite Htaken. discriminate. }
    destruct (execute_branch_exact reject_effects h s imm rs1 rs2 op 4
      Hpc Hregs Hfall Himpossible) as (tr & Hrun).
    exists tr. now rewrite Htaken in Hrun.
Qed.

(** The actual branch compares the two related architectural register values.
    The destination is either the signed branch target or the fallthrough PC. *)
Theorem scalar_sail_board_branch_macro_frames_from_fetch `{FloatOps} ram_size sys h s step_no
    (op : ST.bop) (imm12 : bv 12) (rs1 rs2 : reg_id) tlb' ic txns :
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
  let raw := encode_branch op imm12 rs1 rs2 in
  let imm := bv_concat 13 imm12 (Z_to_bv 1 0) in
  let sail_insn := ST.BTYPE (imm, ST.Regidx rs2, ST.Regidx rs1, op) in
  let taken := branch_taken h op rs1 rs2 in
  let next_pc := if taken then branch_target h imm else bv_add_Z (hart_pc h) 4 in
  let h_read := set_icache (set_tlb h tlb') ic in
  let retired := retire_to h_read next_pc in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (taken = true -> aligned_jump (branch_target h imm) \/ sail_misa_c_enabled s) ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (I_Branch (vm_bop op) rs1 rs2 (sext64 imm))) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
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
    sail_pc final = next_pc /\
    scalar_board_controls_preserved s final /\
    ST.register_lookup sail_reservation_addr_reg final =
      ST.register_lookup sail_reservation_addr_reg s.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv raw imm sail_insn taken
    next_pc h_read retired h_final sys_final Hboundary HS Hwait Hnone Hcm Hfetch_opcode
    Htrace_success Hcy Hir.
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
  set (initial := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  set (body := if taken then put_sail_nextpc initial (branch_target h imm) else initial).
  set (final := tick_clock_state (successful_try_step_state body)).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched initial tlb' ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hinitial & Hfall & Hinitial_frame).
  assert (Heven : bv_bit (hart_pc h) 0 = false).
  { exact (scalar_fetch_base_even _ _ _ _ _ _ _ Hsource_fetch). }
  assert (Htarget : taken = true ->
    @access_vec_dec 64 (branch_target h imm) 0 = Z_to_bv 1 0).
  { intros _. unfold imm. now apply scalar_branch_target_even. }
  assert (Hdecode_misa : ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s).
  { now rewrite Hframe by discriminate. }
  assert (Htarget_initial : taken = true -> aligned_jump (branch_target h imm) \/
    @access_vec_dec 64 (branch_target h imm) 0 = Z_to_bv 1 0 /\ sail_misa_c_enabled initial).
  { intro Htaken. destruct (Hcm Htaken) as [Hword | Hc].
    - now left.
    - right. split; [now apply Htarget |].
      unfold initial. apply HalfwordJumpComposition.sail_misa_c_enabled_put_sail_nextpc.
      unfold sail_misa_c_enabled, SailPostlude.sail_misa_reg in Hc |- *.
      change (Sail._get_Misa_C (ST.register_lookup sail_r_misa fetched) = Z_to_bv 1 1).
      now rewrite Hdecode_misa. }
  destruct (scalar_execute_branch_exact h_read initial imm rs1 rs2 op Hinitial
    Hfall Htarget_initial) as (te & Hexecute).
  assert (Hexec : sail_run handle (Sail.execute sail_insn) (initial, mem)
    Sail.RETIRE_SUCCESS (body, mem) te).
  { apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
    exact Hexecute. }
  assert (Hdecode : sail_run handle (Sail.ext_decode raw)
    (fetched, mem) sail_insn (fetched, mem) []).
  { unfold raw, sail_insn, imm. rewrite sail_decode_branch. constructor. }
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_base handle
    ltac:(intros T e [regs memory]; reflexivity) ltac:(intros; reflexivity)
    ltac:(intros; reflexivity)
    sampled mem fetched mem fetched mem body mem step_no raw sail_insn
    false td [] tf [] te (outcome := Sail.RETIRE_SUCCESS)
    Hdispatch Hreenter Hfetch Hdecode Hlanding I Hexec) as (tb & Hactive_run).
  set (info := active_base_instruction_info sampled raw sail_insn false).
  assert (Hbody : R_hart h_read body).
  { unfold body. destruct taken; [now apply R_hart_put_sail_nextpc | exact Hinitial]. }
  assert (Hnext : sail_nextpc body = next_pc).
  { unfold body, next_pc. destruct taken; [apply sail_nextpc_put_nextpc | exact Hfall]. }
  assert (Hbody_lookup_other : forall r,
    r <> sail_nextpc_reg -> ST.register_lookup r body = ST.register_lookup r initial).
  { intros r Hneq. unfold body. destruct taken; [|reflexivity].
    unfold put_sail_nextpc. apply register_lookup_set_other.
    now apply FenceEquiv.register_beq_false_of_neq. }
  assert (Hbody_frame : scalar_fetch_data_reg_frame (sample_retirement_state s_irq) body).
  { intros r Htlb Hneq. rewrite Hbody_lookup_other by exact Hneq. now apply Hinitial_frame. }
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
    - apply LabeledBoundaryBus.
      eapply StepUsing_Branch with (op := vm_bop op) (rs1 := rs1) (rs2 := rs2) (imm := sext64 imm).
      + exact Hwait.
      + exact Hnone.
      + exact Hsource_fetch.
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
  assert (Hbody_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r body = ST.register_lookup r s).
  { intros r Htlb Hnextpc Hinc Hreg.
    rewrite Hbody_lookup_other by (intros Heq; subst r; discriminate).
    unfold initial, put_sail_nextpc.
    rewrite register_lookup_set_other, Hframe by assumption.
    unfold sampled. rewrite sample_retirement_lookup_other by exact Hinc.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hdevices_final : R_sail_board_devices sys_final final).
  { apply (scalar_successful_postlude_ticks_board_devices sys).
    destruct Hdev as [[Hmsip Hcmp Htime] Hsignals]. constructor.
    - constructor; rewrite Hbody_lookup by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !Hbody_lookup by (reflexivity || discriminate). }
  assert (Htlb_final : hart_tlb h_final = tlb') by reflexivity.
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Htlb_final. apply scalar_ram_store_clock_preserves_direct_cache.
    apply (scalar_direct_cache_lookup_frame tlb' fetched); [|exact Hfetched_cache].
    rewrite Hbody_lookup_other by discriminate.
    unfold initial, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin. unfold final. rewrite (scalar_board_controls_through_clock _ r Hin).
    unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hbody_lookup; reflexivity || discriminate. }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr h_final) final).
  { unfold h_final, retired, h_read, retire_to. cbn [set_sbuf set_pc set_csr hart_csr].
    eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
      [reflexivity|reflexivity| |].
    - unfold final, sail_mip_raw, r_mip.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite Hbody_lookup_other by discriminate.
      unfold initial, put_sail_nextpc.
      rewrite register_lookup_set_other, Hframe by (reflexivity || discriminate).
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final h_final final).
  { exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s
      h_final final ram trace Hschedule Hmacro eq_refl Hrelated_final Hdevices_final Hfinal_cache
      Hfinal_controls Hfinal_mip). }
  exists final, trace. split; [exact Hmain|]. split; [exact Hmacro|]. split; [exact Houtcome|].
  split; [exact Hexecution|]. split.
  - apply (scalar_macro_execution_boundary _ _ _ _ _ _ _ _ Hexecution). constructor; assumption.
  - split.
    + symmetry. exact (R_hart_pc _ _ Hrelated_final).
    + split; [exact Hfinal_controls|].
      unfold final.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      apply Hbody_lookup; reflexivity || discriminate.
Qed.

Theorem scalar_sail_board_branch_macro_from_fetch `{FloatOps} ram_size sys h s step_no
    (op : ST.bop) (imm12 : bv 12) (rs1 rs2 : reg_id) tlb' ic txns :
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
  let raw := encode_branch op imm12 rs1 rs2 in
  let imm := bv_concat 13 imm12 (Z_to_bv 1 0) in
  let sail_insn := ST.BTYPE (imm, ST.Regidx rs2, ST.Regidx rs1, op) in
  let taken := branch_taken h op rs1 rs2 in
  let next_pc := if taken then branch_target h imm else bv_add_Z (hart_pc h) 4 in
  let h_read := set_icache (set_tlb h tlb') ic in
  let retired := retire_to h_read next_pc in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (taken = true -> aligned_jump (branch_target h imm) \/ sail_misa_c_enabled s) ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (I_Branch (vm_bop op) rs1 rs2 (sext64 imm))) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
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
    sail_pc final = next_pc.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv raw imm sail_insn taken
    next_pc h_read retired h_final sys_final Hboundary HS Hwait Hnone Hcm Hfetch Htr Hcy Hir.
  destruct (scalar_sail_board_branch_macro_frames_from_fetch ram_size sys h s step_no op imm12
    rs1 rs2 tlb' ic txns Hboundary HS Hwait Hnone Hcm Hfetch Htr Hcy Hir)
    as (final & trace & Hmain & Hmacro & Houtcome & Hexecution & Hfinal & Hnext & _).
  exists final, trace. exact (conj Hmain (conj Hmacro (conj Houtcome
    (conj Hexecution (conj Hfinal Hnext))))).
Qed.

(** In Bare mode the two successful source fetch transactions and the
    generated 32-bit fetch are obtained from the supplied RAM image. *)
Theorem scalar_sail_board_bare_branch_macro `{FloatOps} ram_size sys h s step_no
    (op : ST.bop) (imm12 : bv 12) (rs1 rs2 : reg_id) :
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
  let raw := encode_branch op imm12 rs1 rs2 in
  let imm := bv_concat 13 imm12 (Z_to_bv 1 0) in
  let taken := branch_taken h op rs1 rs2 in
  let next_pc := if taken then branch_target h imm else bv_add_Z pc 4 in
  let h_read := set_icache (set_tlb h (hart_tlb h)) ic in
  let h_final := set_sbuf (retire_to h_read next_pc) [] in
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
  ram_word32 ram pc = raw ->
  (taken = true -> aligned_jump (branch_target h imm) \/ sail_misa_c_enabled s) ->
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
    R_scalar_board_boundary sys_final h_final final /\
    sail_pc final = next_pc.
Proof.
  intros board cfg irqs mtime rom ram pc hi txns s_irq handle mem bus ic raw imm taken next_pc
    h_read h_final sys_final Hsize Hboundary HS Hwait Hnone Hprofile Hsatp Hbare Halign Hraw
    Hcm Hrange Hpmp
    Hlegal Hcycle Hretire.
  assert (Hfetch_low : bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3).
  { rewrite Hraw. unfold raw. apply encode_branch_low_two. }
  assert (Hfetch_op : forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (I_Branch (vm_bop op) rs1 rs2 (sext64 imm))) (hart_tlb h) ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched tr,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) tr /\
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
    rewrite Hraw in Hsource_fetch, Hfetch.
    unfold raw in Hsource_fetch.
    rewrite vm_decode_branch in Hsource_fetch.
    split; [exact Hsource_fetch |]. split; [exact Hbus |].
    exists sampled, tf. split; [exact Hfetch |]. split; [exact Hcache |].
    intros; reflexivity. }
  apply (scalar_sail_board_branch_macro_from_fetch ram_size sys h s step_no
    op imm12 rs1 rs2 (hart_tlb h) ic txns Hboundary HS Hwait Hnone Hcm Hfetch_op); try assumption.
  unfold txns. repeat first [apply scalar_ram_read_txn_success | constructor].
Qed.
