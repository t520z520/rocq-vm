(** * Integer writeback with the clock, MISA and reservation boundary *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SeqMacroOutcome
  BoundaryOutcomeAgreement SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv
  PCBridge FenceEquiv LrScEquiv WfiBoundary XRegBridge
  IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessUpdateMip ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro ScalarAccessBoardBoundary ScalarAccessBoardControls
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardReservationProfile ScalarAccessBoardTranslationProfile
  ScalarAccessBoardIntWrite ScalarAccessDirectTranslationCache.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_clocked_int_write_from_fetch `{FloatOps} ram_size sys h s step_no
    (len : Z) (raw : word32) (source_insn : Instr) (sail_insn : ST.instruction)
    fetch_result rd value tlb' ic txns :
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
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_write := write_xreg h_read rd value in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) len) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk len raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) fetch_result (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  (forall sampled fetched result td tf te,
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) ->
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
    sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) td ->
    sail_run handle (Sail.fetch tt) (sampled, mem) fetch_result (fetched, mem) tf ->
    sail_run handle (Sail.execute sail_insn)
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) len), mem)
      Sail.RETIRE_SUCCESS (result, mem) te ->
    exists info tr, sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem) (ST.Step_Execute (Sail.RETIRE_SUCCESS, info)) (result, mem) tr) ->
  (forall body, R_hart h_read body ->
    exists trace, sail_run (with_registers reject_effects) (Sail.execute sail_insn)
      body Sail.RETIRE_SUCCESS (sail_xwrite body rd value) trace) ->
  (fetch_instr_direct cfg h txns (FetchOk len raw (Some source_insn) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired) ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_reservation_boundary sys_final h_final final /\
    R_wfi_boundary h_final final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv h_read h_write
    retired h_final sys_final [Hprofile Hreservation] Hwait Hnone Hfetch Hactive Hexecute
    Hsource Htrace.
  pose proof (proj1 (proj1 Hprofile)) as Hboundary.
  destruct (scalar_board_reachable_profile_guards sys h s Hprofile)
    as (Hzero & _ & _ & _ & _ & _ & _ & _ & HS & _).
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { unfold s_irq. destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq (ST.register_lookup sail_priv_reg s_irq)
    Hzero_irq) as [Hcycle Hretire].
  destruct (scalar_sail_board_int_write_macro_frames_from_fetch ram_size sys h s step_no
    len raw source_insn sail_insn fetch_result rd value tlb' ic txns Hboundary HS Hwait Hnone
    Hfetch Hactive Hexecute Hsource Htrace Hcycle Hretire)
    as (final & trace & Hmain & Hmacro & Houtcome & Hexecution & _ & Hcontrols & Hreserve_final).
  assert (Hclocked : scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final).
  { now apply scalar_board_clocked_macro_from_controls. }
  assert (Hkept : hart_wait h_final = hart_wait h /\ hart_reservation h_final = hart_reservation h).
  { change (hart_wait (write_xreg (set_icache (set_tlb h tlb') ic) rd value) = hart_wait h /\
      hart_reservation (write_xreg (set_icache (set_tlb h tlb') ic) rd value) = hart_reservation h).
    unfold write_xreg, set_icache, set_tlb.
    destruct (bool_decide (bv_unsigned rd = 0)); split; reflexivity. }
  destruct Hkept as [Hwait_final Hreservation_final].
  exists final, trace. split; [exact Hmain|]. split; [exact Hmacro|].
  split; [exact Houtcome|]. split; [exact Hclocked|]. split.
  - split.
    + eapply scalar_board_clocked_macro_preserves_reachable_profile; eassumption.
    + unfold R_sail_reservation in *. now rewrite Hreserve_final, Hreservation_final.
  - apply R_wfi_boundary_active. now rewrite Hwait_final.
Qed.

Theorem scalar_sail_board_clocked_base_write_from_fetch `{FloatOps} ram_size sys h s step_no
    (raw : word32) (source_insn : Instr) (sail_insn : ST.instruction)
    rd value tlb' ic txns :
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
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_write := write_xreg h_read rd value in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  decode32 raw = Some source_insn ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  (forall fetched,
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched sail_insn fetched trace) ->
  (forall body, R_hart h_read body ->
    exists trace, sail_run (with_registers reject_effects) (Sail.execute sail_insn)
      body Sail.RETIRE_SUCCESS (sail_xwrite body rd value) trace) ->
  (fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired) ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_reservation_boundary sys_final h_final final /\
    R_wfi_boundary h_final final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv h_read h_write retired
    h_final sys_final Hprofile Hwait Hnone Hvm Hfetch Hdecode Hexecute Hsource Htrace.
  eapply (scalar_sail_board_clocked_int_write_from_fetch ram_size sys h s step_no 4 raw
    source_insn sail_insn (ST.F_Base raw) rd value tlb' ic txns Hprofile Hwait Hnone).
  - intros sampled Hhart Hcache Hcontrols Hmisa.
    rewrite <- Hvm. exact (Hfetch sampled Hhart Hcache Hcontrols).
  - intros sampled fetched result td tf te _ Hmisa Hlanding Hdispatch Hfetch_run Hexec.
    exact (scalar_sail_base_write_active board mem s sampled fetched result step_no raw sail_insn
      td tf te Hdecode Hmisa Hlanding Hdispatch Hfetch_run Hexec).
  - exact Hexecute.
  - exact Hsource.
  - exact Htrace.
Qed.
