(** * Matched source and Sail fence retirement at the exact-PMA boundary *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import IrqEquivActive.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import PCBridge.
From RocqVMProofs.SailEquiv Require Import StoreBuffer.
From RocqVMProofs.SailEquiv Require Import TryStepSuccess.
From RocqVMProofs.SailEquiv Require Import SeqMacro.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessFetchDataFrame.
From RocqVMProofs.SailEquiv Require Import ScalarAccessCounterGates.
From RocqVMProofs.SailEquiv Require Import ScalarAccessUpdateMip.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSampledNoIrq.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardIntWrite.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRetiredMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessMacroObservation.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRetiredState.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require Import SailBoardInputs.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require SailPostlude FenceEquiv.
Import ListNotations.
Open Scope Z_scope.

Local Definition fence_pair_board := sail_rva20s64_board_config 0x80000000.
Local Definition fence_pair_mem sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

(** The result needed by callers that want to prove a board endpoint separately:
    matched source/Sail fetch plus a source instruction step yields the source
    labeled retirement and the actual Sail retirement macro. *)
Theorem scalar_exact_board_fence_pair_from_fetch `{FloatOps}
    (word : word32) (source_insn : Instr) (sail_insn : ST.instruction)
    (decode_sail : Sail.ext_decode word = ST.returnM sail_insn)
    (execute_fence : forall b st mem, exists trace,
      sail_run (sail_scalar_physical_effects b) (Sail.execute sail_insn)
        (st, mem) Sail.RETIRE_SUCCESS (st, mem) trace)
    sys h s step_no tlb ic result_ic txns fetched tf :
  let board := fence_pair_board in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let handle := sail_scalar_physical_effects board in
  let mem := fence_pair_mem sys in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let h_read := set_icache (set_tlb h tlb) result_ic in
  let retired := retire_to h_read (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 word (Some source_insn) tlb ic) ->
  bus_txns_step bus txns ram ram ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base word) (fetched, mem) tf ->
  (forall r, r <> FenceEquiv.sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) ->
  (fetch_instr_direct cfg h txns (FetchOk 4 word (Some source_insn) tlb ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired) ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false
      (tick_clock_state (successful_try_step_state
        (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)))) mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    R_hart h_final (tick_clock_state (successful_try_step_state
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)))).
Proof.
  intros board cfg irqs mtime rom ram s_irq sampled handle mem bus h_read retired h_final
    Hboundary Hwait Hnone Hsource_fetch Hbus Hfetch Hframe Hsource_step.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_value.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware
    Hwaiting Hreservation Hzero Hmisa Hmhartid].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa_value; reflexivity).
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { unfold s_irq. destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq (ST.register_lookup sail_priv_reg s_irq)
    Hzero_irq) as [Hcy Hir].
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched body tlb result_ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & Hnext & Hbody_frame).
  destruct (execute_fence board body mem) as (te & Hexecute).
  assert (Hdecode_misa : ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s).
  { rewrite (Hframe sail_r_misa) by discriminate. unfold sampled, s_irq.
    now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. }
  assert (Hdecode : forall sd,
    ST.register_lookup sail_r_misa sd = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode word)
      sd sail_insn sd trace).
  { intros sd _. rewrite decode_sail. eexists. constructor. }
  destruct (scalar_sail_base_write_active board mem s sampled fetched body step_no
    word sail_insn td tf te Hdecode Hdecode_misa Hlanding Hdispatch Hfetch Hexecute)
    as (info & tb & Hactive_run).
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt).
  { exact (R_hart_active h_read body Hbody Hwait). }
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hactive_irq.
  pose proof (R_hart_no_trigger_index h_read body Hbody) as Htrigger.
  destruct (sail_scalar_macro_retired_from_active board step_no false s mem s_irq body mem
    info ti tb Hirq Hactive_irq Hactive_run Hactive_body Htrigger) as (trace & Hmacro).
  assert (Houtcome : sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired).
  { eapply sail_scalar_macro_observes_active; try eassumption.
    rewrite (R_hart_active h s Hrel Hwait). reflexivity. }
  pose proof (scalar_counter_gates_after_fetch_data (hart_csr h) s_irq body
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcy Hir Hbody_frame) as [Hcycle Hretire].
  pose proof (scalar_retire_to_hart_agrees h_read body Hbody Hcycle Hretire Htrigger) as Hfinal.
  change (R_hart (retire_to h_read (sail_nextpc body))
    (tick_clock_state (successful_try_step_state body))) in Hfinal.
  rewrite Hnext in Hfinal.
  change (R_hart retired (tick_clock_state (successful_try_step_state body))) in Hfinal.
  assert (Hretired_empty : hart_sbuf retired = []).
  { exact (R_hart_sbuf_nil _ _ Hfinal). }
  assert (Hsource : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram).
  { replace txns with (txns ++ map drain_txn (hart_sbuf retired))
      by now rewrite Hretired_empty, app_nil_r.
    eapply LabeledMacro with (event := HBus txns) (h1 := retired) (b1 := ram).
    - exact Hbuffer.
    - apply LabeledBoundaryBus. now apply Hsource_step.
    - exact Hbus.
    - rewrite Hretired_empty. constructor. }
  exists trace. split; [exact Hsource|]. split; [exact Hmacro|].
  split; [exact Houtcome|].
  unfold h_final. rewrite set_sbuf_nil_of_empty by exact Hretired_empty.
  exact Hfinal.
Qed.
