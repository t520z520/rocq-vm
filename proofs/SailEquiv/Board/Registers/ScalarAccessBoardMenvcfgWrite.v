(** * Clocked board retirement for the six machine menvcfg write forms *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts Instances.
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
  CsrEquiv_TrapCsrs CsrEquiv_SupervisorVecSatp MachineRegisterEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require LrScEquiv WfiBoundary CsrExecCore.

From RocqVMProofs.SailEquiv Require Import ScalarAccessCauseModify CsrEquiv_DecodeMscratch PrivEquiv_MretSret.
From RocqVMProofs.SailEquiv Require Import ScalarAccessMachineMenvcfgWriteBody
  ScalarAccessMenvcfgWriteMask ScalarAccessMenvcfgModify ScalarAccessMenvcfgModifyBody.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardTrapCsrRound
  ScalarAccessBoardExactPmaObservedMenvcfgFetch ScalarAccessMenvcfgWriteBoundary.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_menvcfg_write_csr h operand immediate modify :=
  match modify with
  | Some clear => scalar_menvcfg_modify_csr h operand immediate clear
  | None => csr_write (hart_csr h) PrivM scalar_menvcfg_addr (scalar_menvcfg_operand h immediate operand)
  end.

Lemma scalar_menvcfg_write_csr_available h operand immediate modify :
  exists cs', scalar_menvcfg_write_csr h operand immediate modify = Some cs'.
Proof.
  destruct modify as [clear|].
  - exact (scalar_menvcfg_modify_csr_available h operand immediate clear).
  - eexists; reflexivity.
Qed.

Definition scalar_menvcfg_update_writes (operand : reg_id) (modify : option bool) : bool :=
  match modify with
  | Some _ => negb (bool_decide (bv_unsigned operand = 0))
  | None => true
  end.

Definition scalar_menvcfg_update_after h operand modify mtime cs' :=
  scalar_round_csr_after RoundMEnvcfg (scalar_menvcfg_update_writes operand modify) mtime
    (hart_csr h) cs'.

Local Lemma scalar_menvcfg_mask_profile value :
  scalar_menvcfg_fiom_stce_only (bv_and value menvcfg_writable_mask).
Proof.
  rewrite scalar_menvcfg_source_mask_fields.
  exists (bv_bit value 0), (bv_bit value 63). reflexivity.
Qed.

Lemma scalar_menvcfg_update_preserves_profile h operand immediate modify cs' :
  scalar_menvcfg_fiom_stce_only (csr_menvcfg (hart_csr h)) ->
  scalar_menvcfg_write_csr h operand immediate modify = Some cs' ->
  scalar_menvcfg_fiom_stce_only (csr_menvcfg cs').
Proof.
  intros Hold Hwrite. destruct modify as [clear|].
  - rewrite (scalar_menvcfg_modify_selected _ _ _ _ _ Hwrite).
    destruct (bool_decide (bv_unsigned operand = 0)); [exact Hold|].
    apply scalar_menvcfg_mask_profile.
  - inversion Hwrite. apply scalar_menvcfg_mask_profile.
Qed.

Local Lemma scalar_menvcfg_update_modify_after h operand clear mtime cs' :
  scalar_menvcfg_update_after h operand (Some clear) mtime cs' =
    scalar_menvcfg_modify_after h operand mtime cs'.
Proof.
  unfold scalar_menvcfg_update_after, scalar_menvcfg_update_writes,
    scalar_round_csr_after, scalar_menvcfg_modify_after.
  destruct (bool_decide (bv_unsigned operand = 0)); reflexivity.
Qed.

Local Lemma scalar_menvcfg_round_user_enabled initial h :
  R_hart h initial ->
  csr_misa (hart_csr h) = rva20s64_misa ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled ST.Ext_U) initial true initial tr.
Proof.
  intros Hrel Hmisa. apply sail_misa_u_enabled_run.
  change (bv_bit (ST.register_lookup SailPostlude.sail_misa_reg initial) 20 = true).
  rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hrel)), Hmisa. reflexivity.
Qed.

Theorem scalar_sail_board_menvcfg_checked_fetch `{FloatOps} ram_size sys h s step_no
    (operand rd : reg_id) (immediate : bool) (modify : option bool) tlb' ic txns cs' :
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
  let addr := scalar_menvcfg_addr in
  let raw := scalar_menvcfg_update_word operand rd immediate modify in
  let sail_insn := scalar_menvcfg_update_sail_insn operand rd immediate modify in
  let source_insn := scalar_menvcfg_update_insn operand rd immediate modify in
  let old := scalar_csrrw_menvcfg_old h rd in
  let next_pc := bv_add_Z (hart_pc h) 4 in
  let h_read := set_icache (set_tlb h tlb') ic in
  let after := scalar_menvcfg_update_after h operand modify mtime cs' in
  let h_write := write_xreg (set_csr h_read after) rd old in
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
  csr_misa cs = rva20s64_misa ->
  scalar_menvcfg_fiom_stce_only (csr_menvcfg cs) ->
  scalar_menvcfg_write_csr h operand immediate modify = Some cs' ->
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
    ST.register_lookup scalar_menvcfg_reg final = csr_menvcfg cs' /\
    scalar_board_controls_except_menvcfg s final /\
    WfiBoundary.R_wfi_boundary h_final final /\
    (LrScEquiv.R_sail_reservation (hart_reservation h) s -> LrScEquiv.R_sail_reservation (hart_reservation h_final) final) /\
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final =
      ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s.
Proof.
  intros board cfg irqs mtime rom ram s_irq sampled handle mem bus cs priv addr raw sail_insn source_insn
    old next_pc h_read after h_write retired h_final sys_final Hsingle Hhart0 Hbuffer
    Hrel Hdev Hcache Hsoftware HS Hwait Hnone Hmachine Hmisa Hfiom Hwrite Hfetch Htrace Hcy Hir.
  set (operand_value := scalar_menvcfg_operand h immediate operand).
  set (zero := bool_decide (bv_unsigned operand = 0)).
  destruct modify as [clear|].
  - set (source_value := scalar_cause_modify_value (csr_menvcfg cs) operand_value clear).
    assert (Hbranch : if negb zero then csr_write cs PrivM addr source_value = Some cs' else cs' = cs).
    { change (scalar_menvcfg_modify_csr h operand immediate clear = Some cs') in Hwrite.
      unfold scalar_menvcfg_modify_csr in Hwrite.
      change ((if zero then Some cs else csr_write cs PrivM addr source_value) = Some cs') in Hwrite.
      destruct zero; [now inversion Hwrite | exact Hwrite]. }
    assert (Hexec : forall initial,
      R_hart h_read initial ->
      (scalar_round_csr_supervisor RoundMEnvcfg = true -> exists tr, sail_run (with_registers reject_effects)
        (Sail.currentlyEnabled ST.Ext_S) initial true initial tr) ->
      let changed := if negb zero then ST.register_set scalar_menvcfg_reg (csr_menvcfg cs') initial
        else initial in
      let body := sail_xwrite changed rd old in
      (exists trace, sail_run handle (Sail.execute sail_insn) (initial, mem)
        Sail.RETIRE_SUCCESS (body, mem) trace) /\ R_hart h_write body /\
      sail_nextpc body = sail_nextpc initial).
    { intros initial Hinitial HSbody changed body.
      assert (Hwrite_read : scalar_menvcfg_modify_csr h_read operand immediate clear = Some cs')
        by exact Hwrite.
      pose proof (scalar_menvcfg_round_user_enabled initial h_read Hinitial Hmisa) as HU.
      pose proof (scalar_sail_menvcfg_modify_body board mem h_read initial operand rd
        immediate clear mtime cs' Hinitial Hmachine Hfiom HU Hwrite_read) as Hbody.
      unfold h_write, after. rewrite scalar_menvcfg_update_modify_after.
      fold zero in Hbody. unfold body, changed. destruct zero; exact Hbody. }
    pose proof (scalar_menvcfg_modify_source_retires cfg irqs mtime h txns raw tlb' ic
      operand rd immediate clear cs' Hmachine Hwait Hnone Hwrite) as Hsource.
    rewrite <- (scalar_menvcfg_update_modify_after h operand clear mtime cs') in Hsource.
    exact (scalar_sail_board_csr_checked_fetch ram_size sys h s step_no rd RoundMEnvcfg
      tlb' ic txns cs' raw sail_insn source_insn source_value (negb zero)
      Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware HS Hwait Hnone Hmachine
      Hbranch Hfetch Hexec Hsource Htrace Hcy Hir).
  - assert (Hexec : forall initial,
      R_hart h_read initial ->
      (scalar_round_csr_supervisor RoundMEnvcfg = true -> exists tr, sail_run (with_registers reject_effects)
        (Sail.currentlyEnabled ST.Ext_S) initial true initial tr) ->
      let body := sail_xwrite (ST.register_set scalar_menvcfg_reg (csr_menvcfg cs') initial) rd old in
      (exists trace, sail_run handle (Sail.execute sail_insn) (initial, mem)
        Sail.RETIRE_SUCCESS (body, mem) trace) /\ R_hart h_write body /\
      sail_nextpc body = sail_nextpc initial).
    { intros initial Hinitial _.
      pose proof (scalar_menvcfg_round_user_enabled initial h_read Hinitial Hmisa) as HU.
      destruct (sail_execute_machine_menvcfg_csrrw_preserves_relation reject_effects h_read initial
        operand rd immediate mtime cs' Hinitial Hmachine Hfiom HU Hwrite)
        as ((trace & Hrun) & Hstate & Hnextpc).
      cbn zeta in Hrun, Hstate, Hnextpc.
      rewrite ScalarAccessMenvcfgWriteBoundary.scalar_menvcfg_latch_value in Hrun, Hstate, Hnextpc.
      split.
      + exists trace. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
      + exact (conj Hstate Hnextpc). }
    pose proof (machine_menvcfg_csrrw_source_retires cfg irqs mtime h txns raw tlb' ic
      operand rd immediate cs' Hmachine Hwait Hnone Hwrite) as Hsource.
    exact (scalar_sail_board_csr_checked_fetch ram_size sys h s step_no rd RoundMEnvcfg
      tlb' ic txns cs' raw sail_insn source_insn operand_value true
      Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware HS Hwait Hnone Hmachine
      Hwrite Hfetch Hexec Hsource Htrace Hcy Hir).
Qed.
