(** * Clocked exact-board retirement for machine mcountinhibit CSRRS/CSRRC *)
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
  ScalarAccessMachineMcountinhibitRead ScalarAccessMachineMcountinhibitWriteBody
  ScalarAccessMachineMcountinhibitModifyBody MisaPreservation
  ScalarAccessMachineStatusWriteHart ScalarAccessBoardExactPmaObservedMcountinhibitModifyFetch
  CounterCsrWrite AmoEquiv_Op.
From RocqVMProofs.SailEquiv Require SailPostlude ScalarAccessUpdateMip.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_mcountinhibit_round_set initial cs' :
  scalar_round_csr_set initial RoundMcountinhibit (scalar_round_csr_get cs' RoundMcountinhibit) =
    ST.register_set sail_mcountinhibit_reg (csr_mcountinhibit cs') initial.
Proof.
  cbn [scalar_round_csr_set scalar_round_csr_get].
  unfold zext64. now rewrite AmoEquiv_Op.bv_extract_zero_extend32.
Qed.

Theorem scalar_exact_board_mcountinhibit_modify_from_matched_fetch `{FloatOps}
    sys h s step_no (operand rd : reg_id) immediate clear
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
  let raw := scalar_mcountinhibit_modify_word operand rd immediate clear in
  let source_insn := scalar_mcountinhibit_modify_source_insn operand rd immediate clear in
  let sail_insn := scalar_mcountinhibit_modify_sail_insn operand rd immediate clear in
  let old := scalar_mcountinhibit_csrrw_old h rd in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_write := write_xreg (set_csr h_read cs') rd old in
  let next_pc := bv_add_Z (hart_pc h) 4 in
  let zero := bool_decide (bv_unsigned operand = 0) in
  let h_final := set_sbuf
    (scalar_round_csr_retire RoundMcountinhibit (negb zero) (hart_csr h) h_write next_pc) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_priv h = PrivM ->
  scalar_mcountinhibit_modify_csr h operand immediate clear = Some cs' ->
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
    ST.register_lookup sail_mcountinhibit_reg final = csr_mcountinhibit cs' /\
    scalar_board_controls_preserved s final.
Proof.
  intros ram_size board cfg irqs mtime ram rom mem handle bus s_irq sampled raw source_insn sail_insn old
    h_read h_write next_pc zero h_final sys_final Hboundary Hwait Hnone Hmachine Hwrite Hmatch Hsafe.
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
  { unfold raw, sail_insn. rewrite sail_decode_mcountinhibit_modify_exact. constructor. }
  set (source_value := scalar_cause_modify_value
    (zext64 (csr_mcountinhibit (hart_csr h))) (scalar_status_operand h immediate operand) clear).
  assert (Hbranch : if negb zero then
    csr_write (hart_csr h) PrivM scalar_mcountinhibit_addr source_value = Some cs'
    else cs' = hart_csr h).
  { unfold scalar_mcountinhibit_modify_csr in Hwrite. fold zero in Hwrite.
    destruct zero; [now inversion Hwrite|exact Hwrite]. }
  assert (Hexec : forall initial,
    R_hart h_read initial ->
    (scalar_round_csr_supervisor RoundMcountinhibit = true -> exists tr,
      sail_run (with_registers reject_effects) (Sail.currentlyEnabled ST.Ext_S) initial true initial tr) ->
    let changed := if negb zero then
      scalar_round_csr_set initial RoundMcountinhibit (scalar_round_csr_get cs' RoundMcountinhibit)
      else initial in
    let body := sail_xwrite changed rd old in
    (exists trace, sail_run handle (Sail.execute sail_insn) (initial, mem)
      Sail.RETIRE_SUCCESS (body, mem) trace) /\ R_hart h_write body /\
    sail_nextpc body = sail_nextpc initial).
  { intros initial Hinitial _ changed body.
    pose proof (scalar_sail_mcountinhibit_modify_hart_body board mem h_read initial operand rd
      immediate clear cs' Hinitial Hmachine Hwrite) as Hbody.
    unfold body, changed. fold zero in Hbody. destruct zero; [exact Hbody|].
    rewrite scalar_mcountinhibit_round_set. exact Hbody. }
  assert (Hsource_retire : retire_csr_to (hart_csr h) scalar_mcountinhibit_addr (negb zero) h_write next_pc =
    scalar_round_csr_retire RoundMcountinhibit (negb zero) (hart_csr h) h_write next_pc).
  { unfold retire_csr_to, scalar_round_csr_retire, scalar_round_csr_ir_snapshot.
    destruct zero; [|reflexivity].
    cbn [negb] in Hbranch.
    unfold h_write. rewrite MisaPreservation.write_xreg_preserves_csr, Hbranch. reflexivity. }
  pose proof (scalar_mcountinhibit_modify_source_retires cfg irqs mtime h txns raw tlb ic
    operand rd immediate clear cs' Hmachine Hwait Hnone Hwrite) as Hsource.
  change (fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type (fun outcome event => (outcome, event))
      cfg irqs mtime h (HRetired, HBus txns)
      (retire_csr_to (hart_csr h) scalar_mcountinhibit_addr (negb zero) h_write next_pc)) in Hsource.
  rewrite Hsource_retire in Hsource.
  destruct (scalar_sail_board_csr_checked_fetch ram_size sys h s step_no rd RoundMcountinhibit
    tlb ic txns cs' raw sail_insn source_insn source_value (negb zero)
    Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware HS Hwait Hnone Hmachine
    Hbranch ltac:(intros _ _; split; [exact Hsource_fetch|]; split; [exact Hbus|];
      exists fetched, t_fetch, []; exact (conj Hfetch (conj Hfetched_cache (conj Hframe Hdecode))))
    Hexec Hsource Hsafe Hcycle Hretire)
    as (final & trace & Hlabel & Hmacro & Hobs & Hround & Hhart_final & Hdevices_final &
      Hcache_final & Hmip_final & Hpc & Hlink & Hcsr & Hframe_final & Hwait_final &
      Hreserve_final & Hmhartid_final).
  assert (Hregister : ST.register_lookup sail_mcountinhibit_reg final = csr_mcountinhibit cs').
  { change (zext64 (ST.register_lookup sail_mcountinhibit_reg final) =
      zext64 (csr_mcountinhibit cs')) in Hcsr.
    pose proof (f_equal (fun w : word64 => bv_extract 0 32 w) Hcsr) as Hselected.
    unfold zext64 in Hselected.
    now rewrite !AmoEquiv_Op.bv_extract_zero_extend32 in Hselected. }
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
