(** * Successful generated LOAD retirement over an arbitrary bus observation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome StoreBuffer XRegBridge PCBridge ClockBridge MemComposition
  ScalarAccessVirtualEntry ScalarAccessExecuteLoad ScalarAccessActiveLoad
  ScalarAccessLoadDestination ScalarAccessLoadState ScalarAccessRetiredMacro ScalarAccessRetiredState
  HartStateEquiv TryStepSuccess.
From RocqVMProofs.SailEquiv Require Import ScalarAccessMacroObservation BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

(** This is the generated retirement shell from [ScalarAccessLoadMacro], with
    the source bus state separated from Sail's RAM. Device-specific files can
    provide the actual [vmem_read_addr] run and source transactions. *)
Theorem scalar_device_load_macro_from_generated_access `{FloatOps} B
    (bus : BusSlaveRel B) bcfg cfg translate irqs mtime h
    s s_irq fetched addressed read_regs rom ram bus_state step_no exit_wait w (signed : bool)
    (imm : mword 12) (rs rd : reg_id) ai reentrant raw tlb1 ic1 tlb2 (bytes : list byte)
    fetch_bus data_bus irq_trace interrupt_trace reenter_trace fetch_trace info_trace
    address_trace read_trace :
  let handle := sail_scalar_physical_effects bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  let width := width_bytes_Z w in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let body_in := put_sail_nextpc fetched (@SailStdpp.Operators_mwords.add_vec_int 64
    (sail_pc fetched) 4) in
  let h_read := set_icache (set_tlb h tlb2) ic1 in
  let value := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
  let h_final := set_sbuf (retire_to (write_xreg h_read rd value) (bv_add_Z (hart_pc h) 4)) [] in
  let payload := Z_to_bv (Z.to_N (8 * width)) (little_endian_to_bv 8 bytes) in
  let body_out := sail_xwrite read_regs rd value in
  (w = W8 -> signed = true) ->
  length bytes = width_bytes w ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_sbuf h = [] ->
  fetch_instr_using translate cfg h fetch_bus
    (FetchOk 4 raw (Some (I_Load w signed rd rs (sext64 imm))) tlb1 ic1) ->
  load_scalar_using translate cfg (hart_csr h) (hart_priv h) (hart_sbuf h) tlb1
    va w data_bus (LoadOk bytes tlb2) ->
  bus_txns_step bus (fetch_bus ++ data_bus) bus_state bus_state ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) irq_trace ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) None (sample_retirement_state s_irq, mem) interrupt_trace ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) reentrant (sample_retirement_state s_irq, mem) reenter_trace ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state s_irq, mem)
    (ST.F_Base (encode_load w signed imm rs rd)) (fetched, mem) fetch_trace ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  sail_run handle (Sail.default_access_info (ST.Load ST.Data))
    (body_in, mem) ai (body_in, mem) info_trace ->
  sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm)
      (ST.Load ST.Data) ai width)
    (body_in, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (addressed, mem) address_trace ->
  sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
    (addressed, mem) (Values.Ok payload) (read_regs, mem) read_trace ->
  R_xregs h_read read_regs ->
  sail_nextpc read_regs = bv_add_Z (hart_pc h) 4 ->
  ST.register_lookup SailPostlude.sail_hart_state_reg body_out = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg body_out = None ->
  exists trace,
    hart_labeled_macro_step translate cfg irqs mtime bus h bus_state
      (mkHartMacroObservation HRetired (fetch_bus ++ data_bus)) h_final bus_state /\
    sail_macro_step handle step_no exit_wait (fun _ => true) s mem false
      (tick_clock_state (successful_try_step_state body_out)) mem trace /\
    R_pc h_final (tick_clock_state (successful_try_step_state body_out)) /\
    R_xregs h_final (tick_clock_state (successful_try_step_state body_out)) /\
    (R_hart h_read read_regs ->
     clock_gate body_out (ST.register_lookup sail_priv_reg body_out) =
       negb (bv_bit (csr_mcountinhibit (hart_csr (write_xreg h_read rd value))) 0) ->
     ST.register_lookup sail_minstret_increment_reg body_out =
       negb (bv_bit (csr_mcountinhibit (hart_csr (write_xreg h_read rd value))) 2) ->
     R_hart h_final (tick_clock_state (successful_try_step_state body_out))) /\
    (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
     sail_macro_observes_hart_outcome handle step_no exit_wait s mem false trace HRetired).
Proof.
  intros handle mem width va body_in h_read value h_final payload body_out Hw Hbytes Hwait Hpending
    Hempty Hsrcfetch Hsrcload Hbus Hirq Hactive Hinterrupt Hreenter Hfetch Hlanding Hinfo
    Haddr Hread Hx Hnext Hafter Hno_trigger.
  destruct (sail_scalar_load_write_destination bcfg h_read read_regs mem w signed bytes rd
    Hbytes Hw Hx) as (write_trace & Hwrite & Hregisters).
  assert (Hexpl : sail_run handle
    (Sail.vmem_read_explicit (ST.Regidx rs) (Sail.sign_extend' 64 imm) width
      (ST.Load ST.Data) ai false false false)
    (body_in, mem) (Values.Ok payload) (read_regs, mem) (address_trace ++ read_trace)).
  { eapply sail_vmem_read_explicit_success; [intros T e [regs mem']; reflexivity | exact Haddr | exact Hread]. }
  destruct (sail_execute_load_from_access_info handle imm (ST.Regidx rs) (ST.Regidx rd) (negb signed)
    w payload (body_in, mem) (read_regs, mem) (body_out, mem)
    info_trace (address_trace ++ read_trace) write_trace ai Hinfo Hexpl Hwrite)
    as (texec & Hexec & _).
  destruct (sail_run_hart_active_scalar_load bcfg (sample_retirement_state s_irq) mem fetched mem
    body_out mem step_no w signed imm rs rd reentrant interrupt_trace reenter_trace fetch_trace
    texec Hw Hinterrupt Hreenter Hfetch Hlanding Hexec) as [tbody Hbody].
  destruct (sail_scalar_macro_retired_from_active bcfg step_no exit_wait s mem s_irq body_out mem
    _ irq_trace tbody Hirq Hactive Hbody Hafter Hno_trigger) as [trace Hmacro].
  exists trace. split.
  - set (h_ret := retire_to (write_xreg h_read rd value) (bv_add_Z (hart_pc h) 4)).
    assert (Hret_empty : hart_sbuf h_ret = []).
    { unfold h_ret, h_read, retire_to, set_csr, set_pc, write_xreg.
      destruct (decidable.bool_decide (bv_unsigned rd = 0)); exact Hempty. }
    replace (fetch_bus ++ data_bus) with ((fetch_bus ++ data_bus) ++ map drain_txn (hart_sbuf h_ret))
      by (rewrite Hret_empty, app_nil_r; reflexivity).
    eapply LabeledMacro with (event := HBus (fetch_bus ++ data_bus)) (h1 := h_ret) (b1 := bus_state).
    + exact Hempty.
    + apply LabeledBoundaryBus. eapply StepUsing_Load; eassumption.
    + exact Hbus.
    + rewrite Hret_empty. constructor.
  - split; [exact Hmacro | split; [|split; [|split]]].
    + unfold R_pc, successful_try_step_state.
      change (bv_add_Z (hart_pc h) 4 = sail_pc
        (SailPostlude.account_dispatch_state true (put_sail_pc body_out (sail_nextpc body_out)))).
      rewrite SailPostlude.account_dispatch_preserves_pc, sail_pc_put_pc.
      unfold body_out. now rewrite xwrite_preserves_sail_nextpc, Hnext.
    + intro reg. unfold successful_try_step_state.
      change (read_xreg (write_xreg h_read rd value) reg = sail_xread
        (SailPostlude.account_dispatch_state true (put_sail_pc body_out (sail_nextpc body_out))) reg).
      rewrite SailPostlude.account_dispatch_preserves_xread, pc_write_preserves_xread.
      apply Hregisters.
    + intros Hrelated Hcycle Hretire.
      pose proof (R_hart_write_xreg h_read read_regs rd value Hrelated) as Hwrite_related.
      pose proof (scalar_retire_to_hart_agrees _ _ Hwrite_related Hcycle Hretire Hno_trigger) as Hfinal.
      assert (Hpc_commit : sail_nextpc body_out = bv_add_Z (hart_pc h) 4).
      { unfold body_out. now rewrite xwrite_preserves_sail_nextpc, Hnext. }
      fold body_out in Hfinal. rewrite Hpc_commit in Hfinal. unfold h_final.
      set (retired := retire_to (write_xreg h_read rd value) (bv_add_Z (hart_pc h) 4)) in *.
      assert (Hempty_retired : hart_sbuf retired = []).
      { exact (R_hart_sbuf_nil _ _ Hwrite_related). }
      replace (set_sbuf retired []) with retired.
      * exact Hfinal.
      * destruct retired; cbn in Hempty_retired. now subst.
    + intro Hinitial.
      eapply sail_scalar_macro_observes_active; try eassumption.
      rewrite Hinitial. reflexivity.
Qed.
