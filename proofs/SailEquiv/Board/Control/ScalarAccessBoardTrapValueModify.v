(** * Clocked board set and clear of mtval and stval *)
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
  CsrEquiv_TrapCsrs MachineRegisterEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require LrScEquiv WfiBoundary CsrExecCore.

From RocqVMProofs.SailEquiv Require Import ScalarAccessCauseModify CsrEquiv_DecodeMscratch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessTrapValueWrite.
From RocqVMProofs.SailEquiv Require Import ScalarAccessTrapValueModify ScalarAccessTrapValueModifyBody.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardTrapCsrRound.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_trap_value_modify_checked_fetch `{FloatOps} ram_size sys h s step_no
    (operand rd : reg_id) (supervisor immediate clear : bool) tlb' ic txns cs' :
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
  let addr := scalar_trap_value_addr supervisor in
  let op := scalar_cause_modify_op clear in
  let raw := encode_csr_raw addr operand rd immediate op in
  let sail_insn := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate op in
  let source_insn := scalar_trap_value_modify_source_insn supervisor operand rd immediate clear in
  let source_value := scalar_cause_modify_value (scalar_trap_value_get cs supervisor)
    (scalar_trap_value_operand h immediate operand) clear in
  let zero := bool_decide (bv_unsigned operand = 0) in
  let old := scalar_csrrw_trap_value_old h supervisor rd in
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
  scalar_trap_value_modify_csr h supervisor operand immediate clear = Some cs' ->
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
    scalar_trap_value_lookup final supervisor = scalar_trap_value_get cs' supervisor /\
    scalar_board_controls_preserved s final /\
    WfiBoundary.R_wfi_boundary h_final final /\
    (LrScEquiv.R_sail_reservation (hart_reservation h) s -> LrScEquiv.R_sail_reservation (hart_reservation h_final) final) /\
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final =
      ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s.
Proof.
  intros board cfg irqs mtime rom ram s_irq sampled handle mem bus cs priv addr op raw sail_insn source_insn
    source_value zero old next_pc h_read h_write retired h_final sys_final Hsingle Hhart0 Hbuffer
    Hrel Hdev Hcache Hsoftware HS Hwait Hnone Hmachine Hwrite Hfetch Htrace Hcy Hir.
  assert (Hbranch : if negb zero then csr_write cs PrivM addr source_value = Some cs' else cs' = cs).
  { unfold scalar_trap_value_modify_csr in Hwrite.
    change ((if zero then Some cs else csr_write cs PrivM addr source_value) = Some cs') in Hwrite.
    destruct zero; [now inversion Hwrite | exact Hwrite]. }
  assert (Hexec : forall initial,
    R_hart h_read initial ->
    (supervisor = true -> exists tr, sail_run (with_registers reject_effects)
      (Sail.currentlyEnabled ST.Ext_S) initial true initial tr) ->
    let changed := if negb zero then scalar_trap_value_set initial supervisor (scalar_trap_value_get cs' supervisor)
      else initial in
    let body := sail_xwrite changed rd old in
    (exists trace, sail_run handle (Sail.execute sail_insn) (initial, mem)
      Sail.RETIRE_SUCCESS (body, mem) trace) /\ R_hart h_write body /\
    sail_nextpc body = sail_nextpc initial).
  { intros initial Hinitial HSbody changed body.
    assert (Hwrite_read : scalar_trap_value_modify_csr h_read supervisor operand immediate clear = Some cs')
      by exact Hwrite.
    pose proof (scalar_sail_trap_value_modify_body board mem h_read initial supervisor operand rd
      immediate clear cs' Hinitial Hmachine HSbody Hwrite_read) as Hbody.
    fold zero in Hbody. unfold body, changed. destruct zero; exact Hbody. }
  pose proof (scalar_trap_value_modify_source_retires cfg irqs mtime h txns raw tlb' ic
    supervisor operand rd immediate clear cs' Hmachine Hwait Hnone Hwrite) as Hsource.
  destruct supervisor.
  - exact (scalar_sail_board_trap_csr_checked_fetch ram_size sys h s step_no rd TrapSTval
      tlb' ic txns cs' raw sail_insn source_insn source_value (negb zero) Hsingle Hhart0 Hbuffer Hrel Hdev Hcache
      Hsoftware HS Hwait Hnone Hmachine Hbranch Hfetch Hexec Hsource Htrace Hcy Hir).
  - exact (scalar_sail_board_trap_csr_checked_fetch ram_size sys h s step_no rd TrapMTval
      tlb' ic txns cs' raw sail_insn source_insn source_value (negb zero) Hsingle Hhart0 Hbuffer Hrel Hdev Hcache
      Hsoftware HS Hwait Hnone Hmachine Hbranch Hfetch Hexec Hsource Htrace Hcy Hir).
Qed.
