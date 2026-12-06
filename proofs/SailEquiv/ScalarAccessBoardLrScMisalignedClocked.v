(** * Actual clocked access faults for LR.W/D and SC.W/D from paired fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PCBridge ClockBridge FenceEquiv
  SeqMacroOutcome BoundaryOutcomeAgreement IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls
  ScalarAccessBoardClockSchedule ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessPointerMask
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation ScalarAccessOrdinaryTrapHandler ScalarAccessBoardAmoMisaligned
  ScalarAccessBoardLrScMisaligned ScalarAccessLrScMisaligned LrScEquiv.

Open Scope Z_scope.

Local Lemma scalar_address_trap_source_reservation h code va :
  hart_reservation (apply_trap h false code va) = hart_reservation h.
Proof.
  unfold apply_trap. destruct (take_trap _ _ _ _ _ _) as [[priv pc] cs]. reflexivity.
Qed.

Theorem scalar_sail_board_lr_misaligned_macro_from_fetch `{FloatOps}
    ram_size sys h s step_no (raw : word32) txns tlb' ic aw aq rl rd rs1 :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let fva := read_xreg h rs1 in
  let source_insn := I_LR aw aq rl rd rs1 in
  let sail_insn := ST.LOADRES (aq, rl, ST.Regidx rs1,
    width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd) in
  let exc := ExcLoadAccessFault in
  let exception := ST.E_Load_Access_Fault tt in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception fva in
  let outcome := HTrap false code fva in
  let delegated := (negb (bool_decide (priv = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target_priv := if delegated then ST.Supervisor else ST.Machine in
  let h_read := set_icache (set_tlb h tlb') ic in
  let htrap := apply_trap h_read false code fva in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  R_scalar_board_boundary sys h s ->
  R_sail_reservation (hart_reservation h) s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (forall sampled, R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched t_fetch t_decode,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched t_decode /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  is_aligned fva (atomic_width_to_access aw) = false ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    target_priv = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome txns) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_board_boundary sys_final htrap final /\
    R_sail_reservation (hart_reservation htrap) final.
Proof.
  intros board cfg irqs mtime ram rom s_irq handle mem bus cs priv eff fva source_insn sail_insn
    exc exception code ctx outcome delegated vec target_priv h_read htrap sys_final
    Hboundary Hres HS Hwait Hnone Hfetch_op Htrace_success Halign Hprofile Hsatp Hstatus Hpmm
    HEPC Hsd Hmachine Hvec Hclock.
  assert (Hexec : forall body, R_hart h_read body ->
    scalar_board_controls_preserved s body ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true ->
    exists execute_trace,
      sail_run handle (Sail.execute sail_insn)
        (body, mem) (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body))
        (body, mem) execute_trace).
  { intros body Hbody Hcontrols HS_body.
    assert (Hpmm_body : scalar_pmm_disabled body eff).
    { eapply scalar_board_controls_frame_pmm; eassumption. }
    exact (sail_board_lr_misaligned_body_from_profile board h_read body mem aw aq rl rs1 rd
      Hbody Hprofile Hsatp Hstatus HS_body Hpmm_body Halign). }
  pose proof (scalar_source_lr_misaligned_direct cfg irqs mtime h txns 4 raw tlb' ic aw
    aq rl rd rs1 Hwait Hnone) as Hsource.
  destruct (scalar_sail_board_address_trap_macro_from_fetch ram_size sys h s step_no raw txns tlb' ic
    source_insn sail_insn fva exc exception Hboundary HS Hwait Hnone Hfetch_op Htrace_success
    ScalarAccessLoad Hexec (fun Hfetch => Hsource Hfetch Halign) HEPC Hsd Hmachine Hvec Hclock)
    as (final & trace & Hstep & Hsail & Hobs & Hexecution & Hfinal & Hframe & Hres_frame).
  exists final, trace. split; [exact Hstep |]. split; [exact Hsail |]. split; [exact Hobs |].
  split.
  - now apply scalar_board_clocked_macro_from_controls.
  - split; [exact Hfinal |]. unfold R_sail_reservation.
    rewrite Hres_frame. unfold htrap. rewrite scalar_address_trap_source_reservation.
    exact Hres.
Qed.

Theorem scalar_sail_board_sc_misaligned_macro_from_fetch `{FloatOps}
    ram_size sys h s step_no (raw : word32) txns tlb' ic aw aq rl rd rs1 rs2 :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let fva := read_xreg h rs1 in
  let source_insn := I_SC aw aq rl rd rs1 rs2 in
  let sail_insn := ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1,
    width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd) in
  let exc := ExcStoreAccessFault in
  let exception := ST.E_SAMO_Access_Fault tt in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception fva in
  let outcome := HTrap false code fva in
  let delegated := (negb (bool_decide (priv = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target_priv := if delegated then ST.Supervisor else ST.Machine in
  let h_read := set_icache (set_tlb h tlb') ic in
  let htrap := apply_trap h_read false code fva in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  R_scalar_board_boundary sys h s ->
  R_sail_reservation (hart_reservation h) s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (forall sampled, R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched t_fetch t_decode,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched t_decode /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  is_aligned fva (atomic_width_to_access aw) = false ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    target_priv = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome txns) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_board_boundary sys_final htrap final /\
    R_sail_reservation (hart_reservation htrap) final.
Proof.
  intros board cfg irqs mtime ram rom s_irq handle mem bus cs priv eff fva source_insn sail_insn
    exc exception code ctx outcome delegated vec target_priv h_read htrap sys_final
    Hboundary Hres HS Hwait Hnone Hfetch_op Htrace_success Halign Hprofile Hsatp Hstatus Hpmm
    HEPC Hsd Hmachine Hvec Hclock.
  assert (Hexec : forall body, R_hart h_read body ->
    scalar_board_controls_preserved s body ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true ->
    exists execute_trace,
      sail_run handle (Sail.execute sail_insn)
        (body, mem) (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body))
        (body, mem) execute_trace).
  { intros body Hbody Hcontrols HS_body.
    assert (Hpmm_body : scalar_pmm_disabled body eff).
    { eapply scalar_board_controls_frame_pmm; eassumption. }
    exact (sail_board_sc_misaligned_body_from_profile board h_read body mem aw aq rl rs1 rs2 rd
      Hbody Hprofile Hsatp Hstatus HS_body Hpmm_body Halign). }
  pose proof (scalar_source_sc_misaligned_direct cfg irqs mtime h txns 4 raw tlb' ic aw
    aq rl rd rs1 rs2 Hwait Hnone) as Hsource.
  destruct (scalar_sail_board_address_trap_macro_from_fetch ram_size sys h s step_no raw txns tlb' ic
    source_insn sail_insn fva exc exception Hboundary HS Hwait Hnone Hfetch_op Htrace_success
    ScalarAccessStore Hexec (fun Hfetch => Hsource Hfetch Halign) HEPC Hsd Hmachine Hvec Hclock)
    as (final & trace & Hstep & Hsail & Hobs & Hexecution & Hfinal & Hframe & Hres_frame).
  exists final, trace. split; [exact Hstep |]. split; [exact Hsail |]. split; [exact Hobs |].
  split.
  - now apply scalar_board_clocked_macro_from_controls.
  - split; [exact Hfinal |]. unfold R_sail_reservation.
    rewrite Hres_frame. unfold htrap. rewrite scalar_address_trap_source_reservation.
    exact Hres.
Qed.
