(** * Clocked exact-board retirement for machine mcycle and minstret CSRRW/I *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull XRegBridge PCBridge MacroSchedule
  SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessCauseModify ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile ScalarAccessBoardControls
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardTrapCsrRound
  ScalarAccessMachineCounterRead ScalarAccessMachineCounterWriteBody
  ScalarAccessMachineStatusWriteHart ScalarAccessBoardExactPmaObservedCounterWriteFetch
  CounterCsrWrite MisaPreservation.
From RocqVMProofs.SailEquiv Require SailPostlude ScalarAccessUpdateMip.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_counter_csrrw_csr_available h instret operand immediate :
  exists cs', csr_write (hart_csr h) PrivM (scalar_machine_counter_addr instret)
    (scalar_status_operand h immediate operand) = Some cs'.
Proof. destruct instret; eexists; reflexivity. Qed.

Theorem scalar_exact_board_counter_csrrw_from_matched_fetch `{FloatOps}
    sys h s step_no instret (operand rd : reg_id) immediate
    tlb ic txns fetched t_fetch cs' :
  let ram_size := 0x80000000 in
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let raw := scalar_counter_csrrw_word instret operand rd immediate in
  let source_insn := scalar_machine_counter_csrrw_source_insn instret operand rd immediate in
  let sail_insn := scalar_counter_csrrw_sail_insn instret operand rd immediate in
  let old := scalar_machine_counter_csrrw_old h instret rd in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_write := write_xreg (set_csr h_read cs') rd old in
  let next_pc := bv_add_Z (hart_pc h) 4 in
  let h_final := set_sbuf
    (scalar_round_csr_retire (RoundCounter instret) true (hart_csr h) h_write next_pc) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_priv h = PrivM ->
  csr_write (hart_csr h) PrivM (scalar_machine_counter_addr instret)
    (scalar_status_operand h immediate operand) = Some cs' ->
  scalar_exact_board_fetch_match h sampled rom ram txns
    (FetchOk 4 raw (Some source_insn) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary ram_size sys_final h_final final /\
    sail_pc final = next_pc /\
    sail_xread final rd = old /\
    scalar_machine_counter_lookup instret final = scalar_machine_counter_value instret (hart_csr h_final) /\
    scalar_board_controls_preserved s final.
Proof.
  intros ram_size board cfg irqs mtime ram rom mem handle bus s_irq sampled raw source_insn sail_insn old
    h_read h_write next_pc h_final sys_final Hboundary Hwait Hnone Hmachine Hwrite Hmatch Hsafe.
  pose proof (scalar_exact_board_boundary_misa sys h s ram_size Hboundary) as Hmisa_value.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa_value; reflexivity).
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware
    Hwaiting Hreservation Hzero Hmisa Hmhartid].
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { unfold s_irq. destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear _ (ST.register_lookup sail_priv_reg s_irq) Hzero_irq)
    as [Hcycle Hretire].
  destruct Hmatch as (Hsource_fetch & Hbus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  assert (Hdecode : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
    fetched sail_insn fetched []).
  { unfold raw, sail_insn. rewrite sail_decode_counter_csrrw_exact. constructor. }
  assert (Hexec : forall initial,
    R_hart h_read initial ->
    (scalar_round_csr_supervisor (RoundCounter instret) = true -> exists tr,
      sail_run (with_registers reject_effects) (Sail.currentlyEnabled ST.Ext_S) initial true initial tr) ->
    let body := sail_xwrite
      (scalar_round_csr_set initial (RoundCounter instret) (scalar_round_csr_get cs' (RoundCounter instret))) rd old in
    (exists trace, sail_run handle (Sail.execute sail_insn) (initial, mem)
      Sail.RETIRE_SUCCESS (body, mem) trace) /\ R_hart h_write body /\
    sail_nextpc body = sail_nextpc initial).
  { intros initial Hinitial _ body.
    pose proof (proj1 (scalar_machine_counter_write_source_frame instret _ _ _ Hwrite)) as Hselected.
    change (scalar_round_csr_get cs' (RoundCounter instret) =
      scalar_status_operand h immediate operand) in Hselected.
    unfold body. rewrite Hselected.
    exact (scalar_sail_machine_counter_csrrw_hart_body board mem h_read initial instret operand rd immediate
      cs' Hinitial Hmachine Hwrite). }
  pose proof (scalar_machine_counter_csrrw_source_retires cfg irqs mtime h txns raw tlb ic
    instret operand rd immediate cs' Hmachine Hwait Hnone Hwrite) as Hsource.
  pose proof (proj1 (proj2 (scalar_machine_counter_write_source_frame instret _ _ _ Hwrite))) as Hcount.
  assert (Hsource_retire : retire_csr_to (hart_csr h) (scalar_machine_counter_addr instret) true
      h_write next_pc =
    scalar_round_csr_retire (RoundCounter instret) true (hart_csr h) h_write next_pc).
  { unfold retire_csr_to, scalar_round_csr_retire, scalar_round_csr_ir_snapshot, h_write.
    rewrite MisaPreservation.write_xreg_preserves_csr.
    cbn [set_csr hart_csr]. rewrite Hcount.
    destruct instret; reflexivity. }
  change (fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type (fun outcome event => (outcome, event))
      cfg irqs mtime h (HRetired, HBus txns)
      (retire_csr_to (hart_csr h) (scalar_machine_counter_addr instret) true h_write next_pc)) in Hsource.
  rewrite Hsource_retire in Hsource.
  destruct (scalar_sail_board_csr_checked_fetch ram_size sys h s step_no rd (RoundCounter instret)
    tlb ic txns cs' raw sail_insn source_insn (scalar_status_operand h immediate operand) true
    Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware HS Hwait Hnone Hmachine
    ltac:(destruct instret; exact Hwrite) ltac:(intros _ _; split; [exact Hsource_fetch|]; split; [exact Hbus|];
      exists fetched, t_fetch, []; exact (conj Hfetch (conj Hfetched_cache (conj Hframe Hdecode))))
    Hexec Hsource Hsafe Hcycle Hretire)
    as (final & trace & Hlabel & Hmacro & Hobs & Hround & Hhart_final & Hdevices_final &
      Hcache_final & Hmip_final & Hpc & Hlink & Hcsr & Hframe_final & Hwait_final &
      Hreserve_final & Hmhartid_final).
  assert (Hregister : scalar_machine_counter_lookup instret final =
    scalar_machine_counter_value instret (hart_csr h_final)).
  { destruct instret; exact Hcsr. }
  assert (Hclock : scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final).
  { now apply scalar_board_clocked_macro_from_controls. }
  destruct Hround as [Hsource_steps _ _].
  exists final, trace.
  refine (conj Hlabel (conj Hmacro (conj Hobs (conj Hclock
    (conj _ (conj Hpc (conj Hlink (conj Hregister Hframe_final)))))))).
  constructor; try assumption.
  - intros hid Hhid.
    change (<[0%nat := h_final]> (sys_harts sys) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle.
  - change (<[0%nat := h_final]> (sys_harts sys) !! 0%nat = Some h_final).
    apply lookup_insert_eq.
  - exact (R_hart_sbuf_nil _ _ Hhart_final).
  - eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hframe_final.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto.
  - exact (Hreserve_final Hreservation).
  - exact (scalar_board_clock_filters_preserved s final Hframe_final Hzero).
  - exact (scalar_board_silent_schedule_preserves_misa board sys sys_final Hsource_steps Hmisa).
  - exact (eq_trans Hmhartid_final Hmhartid).
Qed.
