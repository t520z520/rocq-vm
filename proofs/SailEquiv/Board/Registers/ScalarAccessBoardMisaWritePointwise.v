(** * Clocked board CSR operations on the configured misa *)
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

From RocqVMProofs.SailEquiv Require Import PrivEquiv_MretSret.
From RocqVMProofs.SailEquiv Require Import ScalarAccessMachineMisaRead ScalarAccessMachineMisaWritePointwise CsrEquiv_MisaConfigured.
From RocqVMProofs.SailEquiv Require Import ScalarAccessCauseModify.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardTrapCsrRound.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_misa_csr_checked_fetch `{FloatOps} ram_size sys h s step_no
    (operand rd : reg_id) (immediate : bool) (op : ST.csrop) tlb' ic txns :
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
  let raw := machine_misa_word operand rd immediate op in
  let sail_insn := machine_misa_insn operand rd immediate op in
  let source_insn := machine_misa_source_insn operand rd immediate op in
  let src := if immediate then zext64 operand else read_xreg h operand in
  let old := machine_misa_source_old h rd in
  let writing := machine_misa_do_write operand op in
  let source_value := match op with
    | ST.CSRRW => src
    | ST.CSRRS => bv_or old src
    | ST.CSRRC => bv_and old (bv_not src)
    end in
  let next_pc := bv_add_Z (hart_pc h) 4 in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_write := write_xreg (set_csr h_read cs) rd old in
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
    ST.register_lookup configured_misa_register final = csr_misa cs /\
    scalar_board_controls_preserved s final /\
    WfiBoundary.R_wfi_boundary h_final final /\
    (LrScEquiv.R_sail_reservation (hart_reservation h) s -> LrScEquiv.R_sail_reservation (hart_reservation h_final) final) /\
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final =
      ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s.
Proof.
  intros board cfg irqs mtime rom ram s_irq sampled handle mem bus cs priv raw sail_insn source_insn
    src old writing source_value next_pc h_read h_write retired h_final sys_final Hsingle Hhart0 Hbuffer
    Hrel Hdev Hcache Hsoftware HS Hwait Hnone Hmachine Hconfigured Hfetch Htrace Hcy Hir.
  assert (Hbranch : if writing then csr_write cs PrivM scalar_misa_addr source_value = Some cs else cs = cs).
  { destruct writing; reflexivity. }
  assert (Hframe_csr : set_csr h_read cs = h_read).
  { unfold h_read, cs. reflexivity. }
  assert (Hexec : forall initial,
    R_hart h_read initial ->
    (scalar_trap_csr_supervisor TrapMisa = true -> exists tr, sail_run (with_registers reject_effects)
      (Sail.currentlyEnabled ST.Ext_S) initial true initial tr) ->
    let changed := if writing then ST.register_set configured_misa_register (csr_misa cs) initial else initial in
    let body := sail_xwrite changed rd old in
    (exists trace, sail_run handle (Sail.execute sail_insn) (initial, mem)
      Sail.RETIRE_SUCCESS (body, mem) trace) /\ R_hart h_write body /\
    sail_nextpc body = sail_nextpc initial).
  { intros initial Hinitial _ changed body.
    unfold h_write at 1. rewrite Hframe_csr.
    exact (scalar_sail_misa_csr_body board mem h_read initial operand rd immediate op
      Hinitial Hmachine Hconfigured). }
  assert (Hsource : fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired).
  { intro Hsourcefetch. unfold retired, h_write. rewrite Hframe_csr.
    replace (write_xreg h_read rd old) with (write_xreg h_read rd (csr_misa cs)).
    2: { unfold old, machine_misa_source_old, write_xreg.
         destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
    exact (machine_misa_source_retires cfg irqs mtime h txns raw tlb' ic
      operand rd immediate op Hmachine Hwait Hnone Hsourcefetch). }
  exact (scalar_sail_board_trap_csr_checked_fetch ram_size sys h s step_no rd TrapMisa
    tlb' ic txns cs raw sail_insn source_insn source_value writing Hsingle Hhart0 Hbuffer Hrel Hdev Hcache
    Hsoftware HS Hwait Hnone Hmachine Hbranch Hfetch Hexec Hsource Htrace Hcy Hir).
Qed.
