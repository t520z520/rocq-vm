(** * Clocked board execution of symbolic MCAUSE and SCAUSE CSRRW *)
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
  ScalarAccessCauseWrite CsrEquiv_TrapCsrs CsrEquiv_SepcScause MachineRegisterEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require LrScEquiv WfiBoundary CsrExecCore.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardTrapCsrRound.

Import ListNotations.
Open Scope Z_scope.

Local Instance scalar_board_cause_regidx_eq : EqDecision ST.regidx := ST.Decidable_eq_regidx.

Local Lemma scalar_cause_csr_frame cs cs' supervisor value :
  csr_write cs PrivM (scalar_cause_addr supervisor) value = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit cs /\
  csr_mip_sw cs' = csr_mip_sw cs /\ sstc_enabled cs' = sstc_enabled cs.
Proof. destruct supervisor; intros Hwrite; inversion Hwrite; repeat split. Qed.

Local Lemma scalar_read_cause_machine cfg cs irqs mtime supervisor :
  csr_read cfg cs PrivM irqs mtime (scalar_cause_addr supervisor) =
  Some (scalar_cause_get cs supervisor).
Proof. destruct supervisor; vm_compute; reflexivity. Qed.

Definition scalar_csrrw_cause_old h supervisor (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
  else scalar_cause_get (hart_csr h) supervisor.

Local Lemma scalar_csrrw_cause_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic supervisor rs1 rd cs' :
  let addr := scalar_cause_addr supervisor in
  let h_read := set_icache (set_tlb h tlb) ic in
  let old := scalar_csrrw_cause_old h supervisor rd in
  let h_write := write_xreg (set_csr h_read cs') rd old in
  let next := bv_add_Z (hart_pc h) 4 in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  csr_write (hart_csr h) PrivM addr (read_xreg h rs1) = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (I_CSRReg CsrRW rd rs1 addr)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to h_write next).
Proof.
  intros addr h_read old h_write next Hpriv Hwait Hnone Hwrite Hfetch.
  assert (Hretire : retire_csr_to (hart_csr h) addr true h_write next = retire_to h_write next).
  { pose proof (proj1 (scalar_cause_csr_frame _ _ _ _ Hwrite)) as Hcount.
    unfold retire_csr_to, retire_to, bump_counters, h_write.
    rewrite MisaPreservation.write_xreg_preserves_csr.
    cbn [set_csr hart_csr]. rewrite <- Hcount.
    unfold addr. destruct supervisor; reflexivity. }
  assert (Hlatch : csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs' = cs').
  { unfold addr. destruct supervisor; reflexivity. }
  rewrite <- Hretire. unfold h_write. rewrite <- Hlatch.
  eapply StepUsing_CSR with (op := CsrRW) (ins := I_CSRReg CsrRW rd rs1 addr)
    (rd := rd) (src_v := read_xreg h rs1) (do_write := true) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - left. exists rs1. repeat split.
  - unfold old, scalar_csrrw_cause_old.
    destruct (bool_decide (bv_unsigned rd = 0)); [reflexivity|].
    rewrite Hpriv. apply scalar_read_cause_machine.
  - now rewrite Hpriv.
Qed.

Local Lemma scalar_cause_hart_lookup h s supervisor :
  R_hart h s -> R_scalar_cause (hart_csr h) s supervisor.
Proof.
  intros Hrel. unfold R_scalar_cause, scalar_cause_lookup.
  destruct supervisor; cbn [scalar_cause_reg scalar_cause_get].
  - exact (R_hart_scause _ _ Hrel).
  - exact (R_mc_mcause _ _ (R_hart_machine_csrs _ _ Hrel)).
Qed.

Local Lemma scalar_cause_lookup_xreg_other supervisor r x :
  sail_xreg r = Some x ->
  ST.register_beq (ST.R_bitvector_64 x) (ST.R_bitvector_64 (scalar_cause_reg supervisor)) = false.
Proof.
  intro Hx. apply register_bitvector_64_beq_false.
  pose proof (sail_xreg_ordinal_range r x Hx).
  destruct supervisor; cbn [scalar_cause_reg ST.num_of_register_bitvector_64]; lia.
Qed.

Local Lemma scalar_cause_set_hart_frame h s supervisor v cs' :
  R_hart h s ->
  csr_write (hart_csr h) PrivM (scalar_cause_addr supervisor) v = Some cs' ->
  R_hart (set_csr h cs') (scalar_cause_set s supervisor (scalar_cause_get cs' supervisor)).
Proof.
  intros Hrel Hwrite.
  destruct Hrel as [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  assert (Hx' : R_xregs (set_csr h cs') (scalar_cause_set s supervisor (scalar_cause_get cs' supervisor))).
  { intro r. specialize (Hx r).
    unfold sail_xread, scalar_cause_set in *.
    destruct (sail_xreg r) as [x|] eqn:Hr; [|exact Hx].
    rewrite register_lookup_set_other by now apply scalar_cause_lookup_xreg_other with (r := r).
    exact Hx. }
  destruct supervisor; inversion Hwrite; subst cs'; constructor.
  all: unfold scalar_cause_set; cbn [scalar_cause_reg scalar_cause_get].
  all: try solve [exact Hx'].
  all: try solve [unfold R_pc, sail_pc in *; rewrite register_lookup_set_other by reflexivity; exact Hpc].
  all: try solve [unfold R_privilege in *; rewrite register_lookup_set_other by reflexivity; exact Hpriv].
  all: try solve [destruct Hmc; constructor;
    first [rewrite register_lookup_set_same; reflexivity | rewrite register_lookup_set_other by reflexivity; assumption]].
  all: try solve [destruct Hsc; constructor;
    first [rewrite register_lookup_set_same; reflexivity | rewrite register_lookup_set_other by reflexivity; assumption]].
  all: try solve [destruct Hextra; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [destruct Hcnt; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [unfold R_counter_inhibit in *; rewrite register_lookup_set_other by reflexivity; exact Hci].
  all: try solve [intro r; unfold sail_fread; rewrite register_lookup_set_other;
    [apply Hfr|apply register_bitvector_64_beq_false; pose proof (sail_freg_num_range r);
      cbn [ST.num_of_register_bitvector_64]; lia]].
  all: try solve [unfold R_fcsr in *; rewrite register_lookup_set_other by reflexivity; exact Hfcsr].
  all: try solve [destruct Hpmp as [Hcfg Haddr]; constructor; intro i;
    [unfold sail_pmpcfg_at | unfold sail_pmpaddr_at]; rewrite register_lookup_set_other by reflexivity;
    [exact (Hcfg i) | exact (Haddr i)]].
  all: try solve [unfold R_wait, sail_hart_state in *; rewrite register_lookup_set_other by reflexivity; exact Hwait].
  all: destruct Hb; constructor; try rewrite register_lookup_set_other by reflexivity; assumption.
Qed.

Local Lemma scalar_board_cause_rd_zero rd :
  Instances.generic_eq (ST.Regidx rd) Sail.zreg = bool_decide (bv_unsigned rd = 0).
Proof.
  unfold Instances.generic_eq. apply bool_decide_ext.
  assert (Hzreg : Sail.zreg = ST.Regidx (Z_to_bv 5 0)).
  { unfold Sail.zreg. f_equal; apply bv_eq; reflexivity. }
  rewrite Hzreg. split.
  - intro Heq. injection Heq as Heq. now rewrite Heq.
  - intro Hz. f_equal. apply bv_eq. exact Hz.
Qed.

Local Lemma scalar_sail_cause_body board mem h s supervisor rs1 rd cs' :
  let old := scalar_csrrw_cause_old h supervisor rd in
  let changed := scalar_cause_set s supervisor (scalar_cause_get cs' supervisor) in
  let body := sail_xwrite changed rd old in
  R_hart h s ->
  hart_priv h = PrivM ->
  (supervisor = true -> exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  csr_write (hart_csr h) PrivM (scalar_cause_addr supervisor) (read_xreg h rs1) = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (ST.CSRReg (scalar_cause_addr supervisor, ST.Regidx rs1, ST.Regidx rd, ST.CSRRW)))
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd old) body /\
  sail_nextpc body = sail_nextpc s.
Proof.
  intros old changed body Hrel Hmachine HS Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  pose proof (scalar_cause_hart_lookup h s supervisor Hrel) as Hold.
  unfold R_scalar_cause in Hold.
  destruct (scalar_execute_cause_csrrw_runs reject_effects s supervisor rs1 rd Hpriv HS) as (tr & Hrun).
  rewrite <- (R_hart_xregs _ _ Hrel rs1), Hold,
    <- (scalar_source_cause_write_value _ _ _ _ Hwrite), scalar_board_cause_rd_zero in Hrun.
  assert (Hzero : Sail.zeros' 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
  rewrite Hzero in Hrun.
  split.
  - exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - unfold body, changed. split.
    + apply R_hart_write_xreg. now apply scalar_cause_set_hart_frame with (v := read_xreg h rs1).
    + rewrite xwrite_preserves_sail_nextpc. unfold sail_nextpc, scalar_cause_set.
      rewrite register_lookup_set_other by (destruct supervisor; reflexivity). reflexivity.
Qed.

Local Lemma scalar_csrrwi_cause_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic supervisor uimm rd cs' :
  let addr := scalar_cause_addr supervisor in
  let h_read := set_icache (set_tlb h tlb) ic in
  let old := scalar_csrrw_cause_old h supervisor rd in
  let h_write := write_xreg (set_csr h_read cs') rd old in
  let next := bv_add_Z (hart_pc h) 4 in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  csr_write (hart_csr h) PrivM addr (zext64 uimm) = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (I_CSRImm CsrRW rd uimm addr)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to h_write next).
Proof.
  intros addr h_read old h_write next Hpriv Hwait Hnone Hwrite Hfetch.
  assert (Hretire : retire_csr_to (hart_csr h) addr true h_write next = retire_to h_write next).
  { pose proof (proj1 (scalar_cause_csr_frame _ _ _ _ Hwrite)) as Hcount.
    unfold retire_csr_to, retire_to, bump_counters, h_write.
    rewrite MisaPreservation.write_xreg_preserves_csr.
    cbn [set_csr hart_csr]. rewrite <- Hcount.
    unfold addr. destruct supervisor; reflexivity. }
  assert (Hlatch : csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs' = cs').
  { unfold addr. destruct supervisor; reflexivity. }
  rewrite <- Hretire. unfold h_write. rewrite <- Hlatch.
  eapply StepUsing_CSR with (op := CsrRW) (ins := I_CSRImm CsrRW rd uimm addr)
    (rd := rd) (src_v := zext64 uimm) (do_write := true) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - right. exists uimm. repeat split.
  - unfold old, scalar_csrrw_cause_old.
    destruct (bool_decide (bv_unsigned rd = 0)); [reflexivity|].
    rewrite Hpriv. apply scalar_read_cause_machine.
  - now rewrite Hpriv.
Qed.

Local Lemma scalar_sail_cause_immediate_body board mem h s supervisor uimm rd cs' :
  let old := scalar_csrrw_cause_old h supervisor rd in
  let changed := scalar_cause_set s supervisor (scalar_cause_get cs' supervisor) in
  let body := sail_xwrite changed rd old in
  R_hart h s ->
  hart_priv h = PrivM ->
  (supervisor = true -> exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  csr_write (hart_csr h) PrivM (scalar_cause_addr supervisor) (zext64 uimm) = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (ST.CSRImm (scalar_cause_addr supervisor, uimm, ST.Regidx rd, ST.CSRRW)))
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd old) body /\
  sail_nextpc body = sail_nextpc s.
Proof.
  intros old changed body Hrel Hmachine HS Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  pose proof (scalar_cause_hart_lookup h s supervisor Hrel) as Hold.
  unfold R_scalar_cause in Hold.
  destruct (scalar_doCSR_cause_csrrw_runs reject_effects s supervisor rd (@Sail.zero_extend' 5 64 uimm)
    (eq_vec uimm (Sail.zeros' 5)) Hpriv HS) as (tdo & Hdo).
  destruct (CsrExecCore.execute_csr_imm_from_doCSR reject_effects s (scalar_cause_addr supervisor)
    uimm rd ST.CSRRW _ tdo Hdo) as (tr & Hrun).
  change (csr_write (hart_csr h) PrivM (scalar_cause_addr supervisor) (@Sail.zero_extend' 5 64 uimm)
    = Some cs') in Hwrite.
  rewrite Hold, <- (scalar_source_cause_write_value _ _ _ _ Hwrite), scalar_board_cause_rd_zero in Hrun.
  assert (Hzero : Sail.zeros' 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
  rewrite Hzero in Hrun.
  split.
  - exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - unfold body, changed. split.
    + apply R_hart_write_xreg. now apply scalar_cause_set_hart_frame with (v := zext64 uimm).
    + rewrite xwrite_preserves_sail_nextpc. unfold sail_nextpc, scalar_cause_set.
      rewrite register_lookup_set_other by (destruct supervisor; reflexivity). reflexivity.
Qed.

Theorem scalar_sail_board_cause_update_checked_fetch `{FloatOps} ram_size sys h s step_no
    (rd : reg_id) (supervisor : bool) tlb' ic txns cs'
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
  let old := scalar_csrrw_cause_old h supervisor rd in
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
  csr_write cs PrivM (scalar_cause_addr supervisor) source_value = Some cs' ->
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
    (supervisor = true -> exists tr, sail_run (with_registers reject_effects)
      (Sail.currentlyEnabled ST.Ext_S) initial true initial tr) ->
    let body := sail_xwrite (scalar_cause_set initial supervisor (scalar_cause_get cs' supervisor)) rd old in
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
    scalar_cause_lookup final supervisor = scalar_cause_get cs' supervisor /\
    scalar_board_controls_preserved s final /\
    WfiBoundary.R_wfi_boundary h_final final /\
    (LrScEquiv.R_sail_reservation (hart_reservation h) s -> LrScEquiv.R_sail_reservation (hart_reservation h_final) final) /\
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final =
      ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s.
Proof.
  intros board cfg irqs mtime rom ram s_irq sampled handle mem bus cs priv old next_pc
    h_read h_write retired h_final sys_final Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware
    HS Hwait Hnone Hmachine Hwrite Hfetch Hexec Hsource Htrace Hcy Hir.
  destruct supervisor.
  - exact (scalar_sail_board_trap_csr_update_checked_fetch ram_size sys h s step_no rd TrapSCause
      tlb' ic txns cs' raw sail_insn source_insn source_value Hsingle Hhart0 Hbuffer Hrel Hdev Hcache
      Hsoftware HS Hwait Hnone Hmachine Hwrite Hfetch Hexec Hsource Htrace Hcy Hir).
  - exact (scalar_sail_board_trap_csr_update_checked_fetch ram_size sys h s step_no rd TrapMCause
      tlb' ic txns cs' raw sail_insn source_insn source_value Hsingle Hhart0 Hbuffer Hrel Hdev Hcache
      Hsoftware HS Hwait Hnone Hmachine Hwrite Hfetch Hexec Hsource Htrace Hcy Hir).
Qed.

Theorem scalar_sail_board_cause_csrrw_operand_checked_fetch `{FloatOps} ram_size sys h s step_no
    (rs1 rd : reg_id) (supervisor immediate : bool) tlb' ic txns cs' :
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
  let raw := encode_csr_raw (scalar_cause_addr supervisor) rs1 rd immediate ST.CSRRW in
  let sail_insn := if immediate then ST.CSRImm (scalar_cause_addr supervisor, rs1, ST.Regidx rd, ST.CSRRW)
    else ST.CSRReg (scalar_cause_addr supervisor, ST.Regidx rs1, ST.Regidx rd, ST.CSRRW) in
  let source_insn := if immediate then I_CSRImm CsrRW rd rs1 (scalar_cause_addr supervisor)
    else I_CSRReg CsrRW rd rs1 (scalar_cause_addr supervisor) in
  let source_value := if immediate then zext64 rs1 else read_xreg h rs1 in
  let old := scalar_csrrw_cause_old h supervisor rd in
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
  csr_write cs PrivM (scalar_cause_addr supervisor) source_value = Some cs' ->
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
    scalar_cause_lookup final supervisor = scalar_cause_get cs' supervisor /\
    scalar_board_controls_preserved s final /\
    WfiBoundary.R_wfi_boundary h_final final /\
    (LrScEquiv.R_sail_reservation (hart_reservation h) s -> LrScEquiv.R_sail_reservation (hart_reservation h_final) final) /\
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final =
      ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s.
Proof.
  intros board cfg irqs mtime rom ram s_irq sampled handle mem bus cs priv raw sail_insn source_insn
    source_value old next_pc h_read h_write retired h_final sys_final Hsingle Hhart0 Hbuffer
    Hrel Hdev Hcache Hsoftware HS Hwait Hnone Hmachine Hwrite Hfetch Htrace Hcy Hir.
  refine (scalar_sail_board_cause_update_checked_fetch ram_size sys h s step_no rd supervisor tlb' ic txns
    cs' raw sail_insn source_insn source_value Hsingle Hhart0 Hbuffer Hrel Hdev Hcache
    Hsoftware HS Hwait Hnone Hmachine Hwrite Hfetch _ _ Htrace Hcy Hir).
  - intros initial Hinitial HS_body. destruct immediate.
    + exact (scalar_sail_cause_immediate_body board mem h_read initial supervisor rs1 rd cs'
        Hinitial Hmachine HS_body Hwrite).
    + exact (scalar_sail_cause_body board mem h_read initial supervisor rs1 rd cs'
        Hinitial Hmachine HS_body Hwrite).
  - intro Hsource_fetch. destruct immediate.
    + exact (scalar_csrrwi_cause_source_retires cfg irqs mtime h txns raw tlb' ic supervisor rs1 rd cs'
        Hmachine Hwait Hnone Hwrite Hsource_fetch).
    + exact (scalar_csrrw_cause_source_retires cfg irqs mtime h txns raw tlb' ic supervisor rs1 rd cs'
        Hmachine Hwait Hnone Hwrite Hsource_fetch).
Qed.

Theorem scalar_sail_board_cause_csrrw_checked_fetch `{FloatOps} ram_size sys h s step_no
    (rs1 rd : reg_id) (supervisor : bool) tlb' ic txns cs' :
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
  let raw := encode_csr_reg (scalar_cause_addr supervisor) rs1 rd ST.CSRRW in
  let sail_insn := ST.CSRReg (scalar_cause_addr supervisor, ST.Regidx rs1, ST.Regidx rd, ST.CSRRW) in
  let old := scalar_csrrw_cause_old h supervisor rd in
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
  csr_write cs PrivM (scalar_cause_addr supervisor) (read_xreg h rs1) = Some cs' ->
  (R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (I_CSRReg CsrRW rd rs1 (scalar_cause_addr supervisor))) tlb' ic) /\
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
    scalar_cause_lookup final supervisor = scalar_cause_get cs' supervisor /\
    scalar_board_controls_preserved s final /\
    WfiBoundary.R_wfi_boundary h_final final /\
    (LrScEquiv.R_sail_reservation (hart_reservation h) s -> LrScEquiv.R_sail_reservation (hart_reservation h_final) final) /\
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final =
      ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s.
Proof.
  cbv zeta.
  intros Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware HS Hwait Hnone Hmachine
    Hwrite Hfetch Htrace Hcycle Hretire.
  exact (scalar_sail_board_cause_csrrw_operand_checked_fetch ram_size sys h s step_no
    rs1 rd supervisor false tlb' ic txns cs' Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware
    HS Hwait Hnone Hmachine Hwrite Hfetch Htrace Hcycle Hretire).
Qed.

Definition scalar_sail_board_cause_csrrwi_checked_fetch `{FloatOps} ram_size sys h s step_no
    (uimm rd : reg_id) (supervisor : bool) tlb' ic txns cs' :=
  scalar_sail_board_cause_csrrw_operand_checked_fetch ram_size sys h s step_no
    uimm rd supervisor true tlb' ic txns cs'.


Theorem scalar_sail_board_cause_csrrw_macro_from_fetch `{FloatOps} ram_size sys h s step_no
    (rs1 rd : reg_id) (supervisor : bool) tlb' ic txns cs' :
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
  let raw := encode_csr_reg (scalar_cause_addr supervisor) rs1 rd ST.CSRRW in
  let sail_insn := ST.CSRReg (scalar_cause_addr supervisor, ST.Regidx rs1, ST.Regidx rd, ST.CSRRW) in
  let old := scalar_csrrw_cause_old h supervisor rd in
  let next_pc := bv_add_Z (hart_pc h) 4 in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_write := write_xreg (set_csr h_read cs') rd old in
  let retired := retire_to h_write next_pc in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  hart_priv h = PrivM ->
  csr_write cs PrivM (scalar_cause_addr supervisor) (read_xreg h rs1) = Some cs' ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (I_CSRReg CsrRW rd rs1 (scalar_cause_addr supervisor))) tlb' ic) /\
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
    R_scalar_board_boundary sys_final h_final final /\
    sail_pc final = next_pc /\
    sail_xread final rd = old /\
    scalar_cause_lookup final supervisor = scalar_cause_get cs' supervisor.
Proof.
  cbv zeta.
  intros Hboundary HS Hwait Hnone Hmachine Hwrite Hfetch Htrace Hcycle Hretire.
  pose proof Hboundary as Hboundary_fields.
  destruct Hboundary_fields as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware].
  destruct (scalar_sail_board_cause_csrrw_checked_fetch
    ram_size sys h s step_no rs1 rd supervisor tlb' ic txns cs' Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware
    HS Hwait Hnone Hmachine Hwrite
    ltac:(intros Hsample Hsample_cache; apply Hfetch; [exact Hsample|exact Hsample_cache|];
      eapply scalar_board_sv39_controls_frame; [apply scalar_board_controls_through_irq_sample|exact Hcontrols])
    Htrace Hcycle Hretire)
    as (final & trace & Hmain & Hmacro & Houtcome & Hexecution & _ & _ & _ & _ & Hpc & Hreg & Hcsr & _).
  exists final, trace. split; [exact Hmain|]. split; [exact Hmacro|].
  split; [exact Houtcome|]. split; [exact Hexecution|]. split.
  - exact (scalar_macro_execution_boundary _ _ _ _ _ _ _ _ Hexecution Hboundary).
  - exact (conj Hpc (conj Hreg Hcsr)).
Qed.
