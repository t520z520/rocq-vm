(** * Clocked board retirement for CSR operations on trap-context registers *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords Instances MachineWord.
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
  CsrEquiv_TrapCsrs CsrEquiv_Mstatus CsrEquiv_SepcScause CsrEquiv_SupervisorRw CsrEquiv_SupervisorVecSatp MachineRegisterEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require LrScEquiv WfiBoundary CsrExecCore.

From RocqVMProofs.SailEquiv Require Import ScalarAccessSenvcfgWriteBody ScalarAccessSenvcfgWriteMask
  ScalarAccessMachineCounterenRead ScalarAccessCounterenWriteExact ScalarAccessCounterenWriteBody
  AmoEquiv_Op ScalarAccessMachineMcountinhibitRead ScalarAccessMachineMcountinhibitWriteBody
  ScalarAccessMcountinhibitRetiredState ScalarAccessCounterWriteRetiredState CounterCsrWrite ScalarAccessMenvcfgWriteMask ScalarAccessMachineMenvcfgWriteBody ScalarAccessMenvcfgWriteBoundary.

Import ListNotations.
Open Scope Z_scope.

Inductive scalar_trap_csr :=
  | TrapMCause | TrapSCause | TrapMTval | TrapSTval | TrapMEpc | TrapSEpc | TrapSScratch | TrapMScratch
  | TrapMTvec | TrapSTvec | TrapMEdeleg | TrapMIdeleg | TrapMIe | TrapSIe | TrapMisa | TrapSatp.

Definition scalar_trap_csr_supervisor target : bool :=
  match target with TrapSCause | TrapSTval | TrapSEpc | TrapSScratch | TrapSTvec | TrapMEdeleg | TrapMIdeleg | TrapMIe | TrapSIe | TrapSatp => true | _ => false end.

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
  | TrapMEdeleg => trap_medeleg_addr
  | TrapMIdeleg => trap_mideleg_addr
  | TrapMIe => trap_mie_addr
  | TrapSIe => Z_to_bv 12 0x104
  | TrapMisa => Z_to_bv 12 0x301
  | TrapSatp => sup_satp_addr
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
  | TrapMEdeleg => ST.medeleg
  | TrapMIdeleg => ST.mideleg
  | TrapMIe => ST.mie
  | TrapSIe => ST.mie
  | TrapMisa => ST.misa
  | TrapSatp => ST.satp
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
  | TrapMEdeleg => csr_medeleg cs
  | TrapMIdeleg => csr_mideleg cs
  | TrapMIe => csr_mie cs
  | TrapSIe => csr_mie cs
  | TrapMisa => csr_misa cs
  | TrapSatp => csr_satp cs
  end.

Definition scalar_trap_csr_lookup s target : word64 :=
  ST.register_lookup (ST.R_bitvector_64 (scalar_trap_csr_register target)) s.

Definition scalar_trap_csr_set s target (value : word64) : ST.regstate :=
  ST.register_set (ST.R_bitvector_64 (scalar_trap_csr_register target)) value s.

Definition scalar_trap_csr_old h target (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
  else match target with
  | TrapSIe => get_sie (hart_csr h)
  | _ => scalar_trap_csr_get (hart_csr h) target
  end.

Definition R_scalar_trap_csr cs s target : Prop :=
  scalar_trap_csr_lookup s target = scalar_trap_csr_get cs target.

Local Lemma scalar_trap_csr_write_frame cs cs' target value :
  csr_write cs PrivM (scalar_trap_csr_addr target) value = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit cs /\
  csr_mip_sw cs' = csr_mip_sw cs /\ sstc_enabled cs' = sstc_enabled cs.
Proof. destruct target; intros Hwrite; inversion Hwrite; try subst cs'; repeat split. Qed.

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
  - exact (R_mc_medeleg _ _ (R_hart_machine_csrs _ _ Hrel)).
  - exact (R_mc_mideleg _ _ (R_hart_machine_csrs _ _ Hrel)).
  - exact (R_mc_mie _ _ (R_hart_machine_csrs _ _ Hrel)).
  - exact (R_mc_mie _ _ (R_hart_machine_csrs _ _ Hrel)).
  - exact (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hrel)).
  - exact (R_hart_satp _ _ Hrel).
Qed.


(** Instructions that write senvcfg can change FIOM while retaining each
    configuration register used by this clocked round, except senvcfg itself. *)
Inductive scalar_round_csr :=
  | RoundTrapCsr (target : scalar_trap_csr)
  | RoundSEnvcfg
  | RoundStimecmp
  | RoundCounteren (supervisor : bool)
  | RoundMEnvcfg
  | RoundStatus (supervisor : bool)
  | RoundMcountinhibit
  | RoundCounter (instret : bool).

Definition scalar_round_csr_supervisor target :=
  match target with
  | RoundTrapCsr csr => scalar_trap_csr_supervisor csr
  | RoundSEnvcfg | RoundStimecmp => true
  | RoundCounteren supervisor => supervisor
  | RoundMEnvcfg => false
  | RoundStatus supervisor => supervisor
  | RoundMcountinhibit => false
  | RoundCounter _ => false
  end.

Definition scalar_round_csr_addr target :=
  match target with
  | RoundTrapCsr csr => scalar_trap_csr_addr csr
  | RoundSEnvcfg => sup_senvcfg_addr
  | RoundStimecmp => sup_stimecmp_addr
  | RoundCounteren supervisor => machine_counteren_read_addr supervisor
  | RoundMEnvcfg => scalar_menvcfg_addr
  | RoundStatus supervisor => if supervisor then sstatus_addr else mstatus_addr
  | RoundMcountinhibit => scalar_mcountinhibit_addr
  | RoundCounter instret => Z_to_bv 12 (if instret then 0xB02 else 0xB00)
  end.

Definition scalar_round_csr_register target : ST.register :=
  match target with
  | RoundTrapCsr csr => ST.R_bitvector_64 (scalar_trap_csr_register csr)
  | RoundSEnvcfg => sup_senvcfg_reg
  | RoundStimecmp => sup_stimecmp_reg
  | RoundCounteren supervisor => machine_counteren_read_reg supervisor
  | RoundMEnvcfg => scalar_menvcfg_reg
  | RoundStatus _ => ST.R_bitvector_64 ST.mstatus
  | RoundMcountinhibit => sail_mcountinhibit_reg
  | RoundCounter instret => if instret then sail_minstret_reg else sail_mcycle_reg
  end.

Definition scalar_round_csr_get cs target :=
  match target with
  | RoundTrapCsr csr => scalar_trap_csr_get cs csr
  | RoundSEnvcfg => csr_senvcfg cs
  | RoundStimecmp => csr_stimecmp cs
  | RoundCounteren supervisor => machine_counteren_value supervisor cs
  | RoundMEnvcfg => csr_menvcfg cs
  | RoundStatus _ => csr_mstatus cs
  | RoundMcountinhibit => zext64 (csr_mcountinhibit cs)
  | RoundCounter instret => if instret then csr_minstret cs else csr_mcycle cs
  end.

Definition scalar_round_csr_old h target (rd : reg_id) :=
  match target with
  | RoundTrapCsr csr => scalar_trap_csr_old h csr rd
  | RoundSEnvcfg => scalar_csrrw_senvcfg_old h rd
  | RoundStimecmp =>
      if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0 else csr_stimecmp (hart_csr h)
  | RoundCounteren supervisor => scalar_csrrw_counteren_old h supervisor rd
  | RoundMEnvcfg => scalar_csrrw_menvcfg_old h rd
  | RoundStatus supervisor => if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
      else if supervisor then get_sstatus (hart_csr h) else mstatus_sync_sd (csr_mstatus (hart_csr h))
  | RoundMcountinhibit => scalar_mcountinhibit_csrrw_old h rd
  | RoundCounter instret => if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
      else if instret then csr_minstret (hart_csr h) else csr_mcycle (hart_csr h)
  end.

Definition scalar_round_csr_lookup s target : word64 :=
  match target with
  | RoundTrapCsr csr => scalar_trap_csr_lookup s csr
  | RoundSEnvcfg => ST.register_lookup sup_senvcfg_reg s
  | RoundStimecmp => ST.register_lookup sup_stimecmp_reg s
  | RoundCounteren supervisor => machine_counteren_lookup s supervisor
  | RoundMEnvcfg => ST.register_lookup scalar_menvcfg_reg s
  | RoundStatus _ => ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s
  | RoundMcountinhibit => zext64 (ST.register_lookup sail_mcountinhibit_reg s)
  | RoundCounter instret => if instret then ST.register_lookup sail_minstret_reg s else ST.register_lookup sail_mcycle_reg s
  end.

Definition scalar_round_csr_set s target (value : word64) : ST.regstate :=
  match target with
  | RoundTrapCsr csr => scalar_trap_csr_set s csr value
  | RoundSEnvcfg => ST.register_set sup_senvcfg_reg value s
  | RoundStimecmp => ST.register_set sup_stimecmp_reg value s
  | RoundCounteren supervisor =>
      ST.register_set (machine_counteren_read_reg supervisor) (bv_extract 0 32 value) s
  | RoundMEnvcfg => ST.register_set scalar_menvcfg_reg value s
  | RoundStatus _ => ST.register_set (ST.R_bitvector_64 ST.mstatus) value s
  | RoundMcountinhibit => ST.register_set sail_mcountinhibit_reg (bv_extract 0 32 value) s
  | RoundCounter instret => if instret then write_minstret_state s value else ST.register_set sail_mcycle_reg value s
  end.

Lemma scalar_round_csr_set_counteren s supervisor cs :
  scalar_round_csr_set s (RoundCounteren supervisor) (scalar_round_csr_get cs (RoundCounteren supervisor)) =
    ST.register_set (machine_counteren_read_reg supervisor) (scalar_counteren_selected supervisor cs) s.
Proof.
  cbn [scalar_round_csr_set scalar_round_csr_get].
  change (machine_counteren_value supervisor cs) with (zext64 (scalar_counteren_selected supervisor cs)).
  unfold zext64. now rewrite AmoEquiv_Op.bv_extract_zero_extend32.
Qed.

Local Ltac scalar_round_csr_cases target :=
  let csr := fresh "csr" in let supervisor := fresh "supervisor" in
  let status_supervisor := fresh "status_supervisor" in
  let instret := fresh "instret" in
  destruct target as [csr | | | supervisor | | status_supervisor | | instret];
    [destruct csr | | | destruct supervisor | | destruct status_supervisor | | destruct instret].

Definition scalar_board_controls_except_senvcfg (s s' : ST.regstate) : Prop :=
  forall r, In r scalar_board_control_registers -> r <> sup_senvcfg_reg ->
    ST.register_lookup r s' = ST.register_lookup r s.

Definition scalar_board_controls_except_menvcfg (s s' : ST.regstate) : Prop :=
  forall r, In r scalar_board_control_registers -> r <> scalar_menvcfg_reg ->
    ST.register_lookup r s' = ST.register_lookup r s.

Definition scalar_round_csr_after target do_write mtime cs cs' :=
  match target with
  | RoundMEnvcfg => if do_write : bool then
      csr_latch_stip_on_stce_disable scalar_menvcfg_addr mtime cs cs'
      else cs'
  | _ => cs'
  end.

Definition scalar_round_csr_ir_snapshot target (do_write : bool) (before after : CsrState) :=
  match target with
  | RoundMcountinhibit => if do_write then before else after
  | _ => after
  end.

Definition scalar_round_csr_suppresses_ir target (do_write : bool) :=
  match target with
  | RoundCounter true => do_write
  | _ => false
  end.

Definition scalar_round_csr_final_value target cs' h_final :=
  match target with
  | RoundCounter _ => scalar_round_csr_get (hart_csr h_final) target
  | _ => scalar_round_csr_get cs' target
  end.

Definition scalar_round_csr_retire target do_write before h next_pc :=
  let after := hart_csr h in
  let snapshot := scalar_round_csr_ir_snapshot target do_write before after in
  set_csr (set_pc h next_pc)
    (bump_counters_with (negb (bv_bit (csr_mcountinhibit after) 0))
      (negb (scalar_round_csr_suppresses_ir target do_write) &&
        negb (bv_bit (csr_mcountinhibit snapshot) 2)) after).

Definition scalar_round_csr_controls target s s' : Prop :=
  match target with
  | RoundTrapCsr _ | RoundStimecmp | RoundCounteren _ | RoundStatus _ | RoundMcountinhibit | RoundCounter _ =>
      scalar_board_controls_preserved s s'
  | RoundSEnvcfg => scalar_board_controls_except_senvcfg s s'
  | RoundMEnvcfg => scalar_board_controls_except_menvcfg s s'
  end.

Local Lemma scalar_round_csr_write_frame cs cs' target value :
  csr_write cs PrivM (scalar_round_csr_addr target) value = Some cs' ->
  (target <> RoundMcountinhibit -> csr_mcountinhibit cs' = csr_mcountinhibit cs) /\
  (target <> RoundMEnvcfg ->
    csr_mip_sw cs' = csr_mip_sw cs /\ sstc_enabled cs' = sstc_enabled cs).
Proof.
  destruct target as [target | | | supervisor | | status_supervisor | | instret].
  - intro Hwrite. destruct (scalar_trap_csr_write_frame cs cs' target value Hwrite) as (Hcount & Hsw & Hstce).
    auto.
  - intros Hwrite. inversion Hwrite. repeat split.
  - intros Hwrite. inversion Hwrite. repeat split.
  - destruct supervisor; intros Hwrite; inversion Hwrite; repeat split.
  - intros Hwrite. inversion Hwrite. split; [reflexivity|congruence].
  - destruct status_supervisor; intros Hwrite; inversion Hwrite; repeat split.
  - intros Hwrite. inversion Hwrite. split; [congruence|]. repeat split.
  - destruct instret; intros Hwrite; inversion Hwrite; repeat split.
Qed.

Local Lemma scalar_round_csr_hart_lookup h s target :
  R_hart h s -> scalar_round_csr_lookup s target = scalar_round_csr_get (hart_csr h) target.
Proof.
  destruct target as [target | | | supervisor | | status_supervisor | | instret].
  - exact (scalar_trap_csr_hart_lookup h s target).
  - exact (R_hart_senvcfg h s).
  - exact (R_hart_stimecmp h s).
  - intro Hrel. destruct supervisor.
    + exact (f_equal zext64 (R_hart_scounteren h s Hrel)).
    + exact (f_equal zext64 (R_hart_mcounteren h s Hrel)).
  - exact (R_hart_menvcfg h s).
  - intros Hrel. exact (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)).
  - intro Hrel. cbn [scalar_round_csr_lookup scalar_round_csr_get].
    exact (f_equal zext64 (eq_sym (R_hart_counter_inhibit _ _ Hrel))).
  - intro Hrel. destruct (R_hart_counters _ _ Hrel) as [Hcy Hir].
    destruct instret; simpl; symmetry; assumption.
Qed.

Theorem scalar_sail_board_csr_checked_fetch `{FloatOps} ram_size sys h s step_no
    (rd : reg_id) (target : scalar_round_csr) tlb' ic txns cs'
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
  let old := scalar_round_csr_old h target rd in
  let next_pc := bv_add_Z (hart_pc h) 4 in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_write := write_xreg (set_csr h_read (scalar_round_csr_after target do_write mtime cs cs')) rd old in
  let retired := scalar_round_csr_retire target do_write cs h_write next_pc in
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
  (if do_write then csr_write cs PrivM (scalar_round_csr_addr target) source_value = Some cs'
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
    (scalar_round_csr_supervisor target = true -> exists tr, sail_run (with_registers reject_effects)
      (Sail.currentlyEnabled ST.Ext_S) initial true initial tr) ->
    let changed := if do_write then scalar_round_csr_set initial target (scalar_round_csr_get cs' target)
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
    scalar_round_csr_lookup final target = scalar_round_csr_final_value target cs' h_final /\
    scalar_round_csr_controls target s final /\
    WfiBoundary.R_wfi_boundary h_final final /\
    (LrScEquiv.R_sail_reservation (hart_reservation h) s -> LrScEquiv.R_sail_reservation (hart_reservation h_final) final) /\
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final =
      ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s.
Proof.
  intros board cfg irqs mtime rom ram s_irq sampled handle mem bus cs priv old next_pc
    h_read h_write retired h_final sys_final Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware
    HS Hwait Hnone Hmachine Hwrite
    Hfetch_opcode Hexecute_callback Hsource_callback Htrace_success Hcy Hir.
  assert (Hcsr_frame : (target <> RoundMcountinhibit -> csr_mcountinhibit cs' = csr_mcountinhibit cs) /\    (target <> RoundMEnvcfg ->
      csr_mip_sw cs' = csr_mip_sw cs /\ sstc_enabled cs' = sstc_enabled cs)).
  { destruct do_write.
    - exact (scalar_round_csr_write_frame _ _ _ _ Hwrite).
    - now rewrite Hwrite. }
  destruct Hcsr_frame as (Hcount & Hsoftware_frame).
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
  set (changed := if do_write then scalar_round_csr_set initial target (scalar_round_csr_get cs' target)
    else initial).
  assert (Hstate_frame : forall r,
    ST.register_beq r (scalar_round_csr_register target) = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_lookup r changed = ST.register_lookup r initial).
  { intros r Hneq Hinc. unfold changed, scalar_round_csr_set.
    destruct do_write; [|reflexivity].
    destruct target as [csr | | | supervisor | | status_supervisor | | instret];
      unfold scalar_trap_csr_set; try (apply register_lookup_set_other; exact Hneq).
    destruct instret; [unfold write_minstret_state; rewrite register_lookup_set_other by exact Hinc|];
      apply register_lookup_set_other; exact Hneq. }
  assert (Hincrement : ST.register_lookup sail_minstret_increment_reg changed =
    if scalar_round_csr_suppresses_ir target do_write then false
    else ST.register_lookup sail_minstret_increment_reg initial).
  { unfold changed, scalar_round_csr_suppresses_ir, scalar_round_csr_set.
    destruct do_write; [|destruct target; try reflexivity; destruct instret; reflexivity].
    scalar_round_csr_cases target; unfold scalar_trap_csr_set, write_minstret_state;
      first [apply register_lookup_set_same | rewrite register_lookup_set_other by reflexivity; reflexivity]. }
  set (body := sail_xwrite changed rd old).
  set (final := tick_clock_state (successful_try_step_state body)).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched initial tlb' ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hinitial & Hfall & Hinitial_frame).
  assert (Hmisa_initial : ST.register_lookup sail_r_misa initial = ST.register_lookup sail_r_misa s).
  { unfold initial, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    rewrite Hframe by discriminate. exact Hsample_misa. }
  assert (HS_body : scalar_round_csr_supervisor target = true -> exists tr, sail_run (with_registers reject_effects)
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
  assert (Hcsr : hart_csr h_write = scalar_round_csr_after target do_write mtime cs cs').
  { unfold h_write. rewrite MisaPreservation.write_xreg_preserves_csr. reflexivity. }
  set (snapshot := scalar_round_csr_ir_snapshot target do_write cs (hart_csr h_write)).
  assert (Hsnapshot : csr_mcountinhibit snapshot = csr_mcountinhibit cs).
  { unfold snapshot. rewrite Hcsr.
    destruct target as [target | | | supervisor | | status_supervisor | | instret].
    all: try solve [apply Hcount; discriminate].
    - cbn [scalar_round_csr_ir_snapshot scalar_round_csr_after].
      destruct do_write;
        try (rewrite scalar_menvcfg_latch_count); apply Hcount; discriminate.
    - cbn [scalar_round_csr_ir_snapshot scalar_round_csr_after].
      destruct do_write; [reflexivity|now rewrite Hwrite]. }
  assert (Hcycle : clock_gate body (ST.register_lookup sail_priv_reg body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h_write)) 0)).
  { apply clock_gate_agrees; [exact (R_hart_counter_inhibit _ _ Hbody)|].
    change (Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) (sail_xwrite changed rd old))
      (ST.register_lookup sail_priv_reg (sail_xwrite changed rd old)) = ('b"0")).
    rewrite (sail_xwrite_lookup_other_number changed rd old ST.mcyclecfg) by
      (cbn [ST.num_of_register_bitvector_64]; lia).
    rewrite (sail_xwrite_lookup_other_bucket changed rd old sail_priv_reg) by (intros; discriminate).
    rewrite !Hstate_frame by (scalar_round_csr_cases target; reflexivity).
    rewrite !Hinitial_frame by discriminate.
    now rewrite !sample_retirement_lookup_other by reflexivity. }
  set (inc_ir := negb (scalar_round_csr_suppresses_ir target do_write) &&
    negb (bv_bit (csr_mcountinhibit snapshot) 2)).
  assert (Hretire : ST.register_lookup sail_minstret_increment_reg body = inc_ir).
  { change (ST.register_lookup sail_minstret_increment_reg (sail_xwrite changed rd old) = inc_ir).
    rewrite (sail_xwrite_lookup_other_bucket changed rd old sail_minstret_increment_reg) by
      (intros; discriminate).
    rewrite Hincrement. unfold inc_ir. rewrite Hsnapshot, Hretire0.
    destruct (scalar_round_csr_suppresses_ir target do_write); reflexivity. }
  pose proof (scalar_retire_with_sampled_ir_hart_agrees h_write body inc_ir
    Hbody Hcycle Hretire Htrigger) as Hfinal.
  change (R_hart (scalar_round_csr_retire target do_write cs h_write (sail_nextpc body)) final) in Hfinal.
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
    ST.register_beq r (scalar_round_csr_register target) = false ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r changed = ST.register_lookup r s).
  { intros r Htlb Hms Hnextpc Hinc Hreg.
    rewrite Hstate_frame by assumption. unfold initial, put_sail_nextpc.
    rewrite register_lookup_set_other, Hframe by assumption.
    unfold sampled. rewrite sample_retirement_lookup_other by exact Hinc.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hdevices_final : R_sail_board_devices sys_final final).
  { apply (scalar_successful_postlude_ticks_board_devices sys).
    change (R_sail_board_devices sys (sail_xwrite changed rd old)).
    apply scalar_ram_load_wb_preserves_board_devices.
    destruct Hdev as [[Hmsip Hcmp Htime] Hsignals]. constructor.
    - constructor; rewrite Hchanged_lookup by (scalar_round_csr_cases target; reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !Hchanged_lookup by (scalar_round_csr_cases target; reflexivity || discriminate). }
  assert (Htlb_final : hart_tlb h_final = tlb').
  { unfold h_final, retired, h_write, h_read, scalar_round_csr_retire, set_sbuf, set_pc, set_csr, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Htlb_final. apply scalar_ram_load_clock_preserves_direct_cache.
    apply (scalar_direct_cache_lookup_frame tlb' fetched); [|exact Hfetched_cache].
    rewrite Hstate_frame by (scalar_round_csr_cases target; reflexivity). unfold initial, put_sail_nextpc.
    now rewrite register_lookup_set_other by reflexivity. }
  assert (Hframed_control : forall r, In r scalar_board_control_registers ->
    ST.register_beq r (scalar_round_csr_register target) = false ->
    ST.register_lookup r final = ST.register_lookup r s).
  { intros r Hin Hregister.
    change (ST.register_lookup r
      (tick_clock_state (successful_try_step_state (sail_xwrite changed rd old))) =
      ST.register_lookup r s).
    rewrite (scalar_board_controls_through_clock _ r Hin),
      (scalar_board_controls_through_xwrite _ _ _ r Hin).
    unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hchanged_lookup; exact Hregister || reflexivity || discriminate. }
  assert (Hfinal_controls : scalar_round_csr_controls target s final).
  { destruct target as [target | | | supervisor | | status_supervisor | | instret].
    - intros r Hin. apply Hframed_control; [exact Hin|].
      unfold scalar_board_control_registers in Hin.
      repeat destruct Hin as [<-|Hin]; try contradiction;
        destruct target; reflexivity.
    - intros r Hin Hneq. apply Hframed_control; [exact Hin|].
      unfold scalar_board_control_registers in Hin.
      repeat destruct Hin as [<-|Hin]; try contradiction; reflexivity.
    - intros r Hin. apply Hframed_control; [exact Hin|].
      unfold scalar_board_control_registers in Hin.
      repeat destruct Hin as [<-|Hin]; try contradiction; reflexivity.
    - intros r Hin. apply Hframed_control; [exact Hin|].
      unfold scalar_board_control_registers in Hin.
      repeat destruct Hin as [<-|Hin]; try contradiction;
        destruct supervisor; reflexivity.
    - intros r Hin Hneq. apply Hframed_control; [exact Hin|].
      unfold scalar_board_control_registers in Hin.
      repeat destruct Hin as [<-|Hin]; try contradiction; reflexivity.
    - intros r Hin. apply Hframed_control; [exact Hin|].
      unfold scalar_board_control_registers in Hin.
      repeat destruct Hin as [<-|Hin]; try contradiction; reflexivity.
    - intros r Hin. apply Hframed_control; [exact Hin|].
      unfold scalar_board_control_registers in Hin.
      repeat destruct Hin as [<-|Hin]; try contradiction; reflexivity.
    - intros r Hin. apply Hframed_control; [exact Hin|].
      unfold scalar_board_control_registers in Hin.
      repeat destruct Hin as [<-|Hin]; try contradiction;
        destruct instret; reflexivity. }
  assert (Hmhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final =
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s).
  { unfold final.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    change (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) (sail_xwrite changed rd old) =
      ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s).
    rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia).
    now rewrite Hchanged_lookup by (scalar_round_csr_cases target; reflexivity || discriminate). }
  assert (Hwaiting : WfiBoundary.R_wfi_boundary h_final final).
  { apply WfiBoundary.R_wfi_boundary_active.
    unfold h_final, retired, h_write, scalar_round_csr_retire, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hwait. }
  assert (Hreserve : LrScEquiv.R_sail_reservation (hart_reservation h) s -> LrScEquiv.R_sail_reservation (hart_reservation h_final) final).
  { unfold LrScEquiv.R_sail_reservation. intro Hreservation.
    assert (Hsource_reservation : hart_reservation h_final = hart_reservation h).
    { unfold h_final, retired, h_write, scalar_round_csr_retire, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
    rewrite Hsource_reservation. unfold final.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    change (ST.register_lookup LrScEquiv.sail_reservation_addr_reg (sail_xwrite changed rd old) =
      hart_reservation h).
    rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate).
    rewrite Hchanged_lookup by (scalar_round_csr_cases target; reflexivity || discriminate).
    exact Hreservation. }
  assert (Hraw : sail_mip_raw final = sail_mip_raw s_irq).
  { change (sail_mip_raw
        (tick_clock_state (successful_try_step_state (sail_xwrite changed rd old))) = sail_mip_raw s_irq).
      unfold sail_mip_raw, r_mip.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia).
      rewrite Hstate_frame by (scalar_round_csr_cases target; reflexivity). unfold initial, put_sail_nextpc.
      rewrite register_lookup_set_other, Hframe by (reflexivity || discriminate).
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
  }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr h_final) final).
  { unfold h_final, retired, scalar_round_csr_retire. cbn [set_sbuf set_pc set_csr hart_csr].
    rewrite Hcsr.
    destruct target as [target | | | supervisor | | status_supervisor | | instret].
    all: try solve [destruct (Hsoftware_frame ltac:(discriminate)) as [Hsw Hiom];
      eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
      [exact Hsw | exact Hiom | exact Hraw | eapply scalar_software_mip_frame_of_boundary; eassumption]].
    destruct do_write.
    - eapply scalar_menvcfg_write_sampled_stip_frame_after_clock; eassumption.
    - rewrite Hwrite. eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
        try reflexivity; [exact Hraw | eapply scalar_software_mip_frame_of_boundary; eassumption]. }
  assert (Hvalue : scalar_round_csr_lookup final target = scalar_round_csr_final_value target cs' h_final).
  { rewrite (scalar_round_csr_hart_lookup h_final final target Hrelated_final).
    unfold h_final, retired, scalar_round_csr_retire.
    cbn [set_sbuf set_pc set_csr hart_csr bump_counters bump_counters_with set_counters].
    rewrite Hcsr. scalar_round_csr_cases target; try reflexivity.
    destruct do_write; [apply scalar_menvcfg_latch_value|reflexivity]. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final h_final final).
  { destruct target as [target | | | supervisor | | status_supervisor | | instret];
      try solve [exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s
        h_final final ram trace Hschedule Hmacro eq_refl Hrelated_final Hdevices_final Hfinal_cache
        Hfinal_controls Hfinal_mip)].
    all: constructor; [exact Hschedule | exists false, trace; exact Hmacro |].
    all: intro Hin; constructor; try assumption.
    all: try solve [intros hid Hhid;
        change (<[0%nat := h_final]> (sys_harts sys) !! hid = None);
        rewrite lookup_insert_ne by congruence;
        now apply (scalar_boundary_single_hart _ _ _ Hin)].
    all: try solve [change (<[0%nat := h_final]> (sys_harts sys) !! 0%nat = Some h_final);
        apply lookup_insert_eq].
    all: try reflexivity.
    - destruct (scalar_boundary_controls _ _ _ Hin) as [Hpma Hhtif Hukte Hsse Hpbmt].
        constructor.
        * rewrite Hfinal_controls; [exact Hpma | simpl; tauto | discriminate].
        * rewrite Hfinal_controls; [exact Hhtif | simpl; tauto | discriminate].
        * change (Sail._get_SEnvcfg_UKTE (scalar_round_csr_lookup final RoundSEnvcfg) =
            MachineWord.N_to_word 1 0).
          rewrite Hvalue. cbn [scalar_round_csr_final_value scalar_round_csr_get]. destruct do_write.
          -- change (csr_write cs PrivM sup_senvcfg_addr source_value = Some cs') in Hwrite.
             rewrite (scalar_source_senvcfg_write_value _ _ _ Hwrite), senvcfg_source_mask_fiom.
             destruct (bv_bit source_value 0); reflexivity.
          -- rewrite Hwrite.
             change (Sail._get_SEnvcfg_UKTE (csr_senvcfg (hart_csr h)) = MachineWord.N_to_word 1 0).
             rewrite <- (R_hart_senvcfg h s Hrel). exact Hukte.
        * rewrite Hfinal_controls; [exact Hsse | simpl; tauto | discriminate].
        * rewrite Hfinal_controls; [exact Hpbmt | simpl; tauto | discriminate].
    - assert (Hmen : ST.register_lookup scalar_menvcfg_reg final =
          csr_menvcfg cs') by exact Hvalue.
      assert (Hold_men : ST.register_lookup scalar_menvcfg_reg s = csr_menvcfg cs)
        by exact (R_hart_menvcfg h s Hrel).
      destruct (scalar_boundary_controls _ _ _ Hin) as [Hpma Hhtif Hukte Hsse Hpbmt].
      constructor.
      + rewrite Hfinal_controls; [exact Hpma|simpl; tauto|discriminate].
      + rewrite Hfinal_controls; [exact Hhtif|simpl; tauto|discriminate].
      + rewrite Hfinal_controls; [exact Hukte|simpl; tauto|discriminate].
      + change (Sail._get_MEnvcfg_SSE (ST.register_lookup scalar_menvcfg_reg final) =
          MachineWord.N_to_word 1 0).
        rewrite Hmen. destruct do_write.
        * assert (Hmasked : csr_menvcfg cs' = bv_and source_value menvcfg_writable_mask)
            by (inversion Hwrite; reflexivity).
          rewrite Hmasked, scalar_menvcfg_source_mask_fields.
          destruct (bv_bit source_value 0), (bv_bit source_value 63); apply bv_eq; vm_compute; reflexivity.
        * rewrite Hwrite, <- Hold_men. exact Hsse.
      + change (Sail._get_MEnvcfg_PBMTE (ST.register_lookup scalar_menvcfg_reg final) =
          MachineWord.N_to_word 1 0).
        rewrite Hmen. destruct do_write.
        * assert (Hmasked : csr_menvcfg cs' = bv_and source_value menvcfg_writable_mask)
            by (inversion Hwrite; reflexivity).
          rewrite Hmasked, scalar_menvcfg_source_mask_fields.
          destruct (bv_bit source_value 0), (bv_bit source_value 63); apply bv_eq; vm_compute; reflexivity.
        * rewrite Hwrite, <- Hold_men. exact Hpbmt. }
  exists final, trace. split; [exact Hmain|]. split; [exact Hmacro|]. split; [exact Houtcome|].
  split; [exact Hexecution|]. split; [exact Hrelated_final|].
  split; [exact Hdevices_final|]. split; [exact Hfinal_cache|]. split; [exact Hfinal_mip|].
  split.
    + symmetry. exact (R_hart_pc _ _ Hrelated_final).
    + split.
      * rewrite <- (R_hart_xregs _ _ Hrelated_final rd).
        destruct target as [target | | | supervisor | | status_supervisor | | instret];
          unfold read_xreg, old, scalar_round_csr_old, scalar_trap_csr_old, scalar_csrrw_senvcfg_old, scalar_csrrw_counteren_old, scalar_csrrw_menvcfg_old, scalar_mcountinhibit_csrrw_old;
          destruct (bool_decide (bv_unsigned rd = 0)) eqn:Hrd_zero; try reflexivity;
          unfold h_final, retired, h_write, scalar_round_csr_retire, set_sbuf, set_pc, set_csr, write_xreg;
          cbv [old scalar_round_csr_old scalar_trap_csr_old scalar_csrrw_senvcfg_old scalar_csrrw_counteren_old scalar_csrrw_menvcfg_old scalar_mcountinhibit_csrrw_old];
          rewrite !Hrd_zero; cbn; first [reflexivity | now rewrite bool_decide_true].
      * exact (conj Hvalue (conj Hfinal_controls (conj Hwaiting (conj Hreserve Hmhartid)))).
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
  exact (scalar_sail_board_csr_checked_fetch ram_size sys h s step_no rd
    (RoundTrapCsr target) tlb' ic txns cs' raw sail_insn source_insn source_value do_write
    Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware HS Hwait Hnone Hmachine
    Hwrite Hfetch_opcode Hexecute_callback Hsource_callback Htrace_success Hcy Hir).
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
