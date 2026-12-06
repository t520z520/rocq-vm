(** * Paired successful scalar STORE at the instruction boundary *)
From Stdlib Require Import List ZArith Lia Ring.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Machine Require Import Virt.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacro SeqMacroOutcome XRegBridge PCBridge ClockBridge MemComposition
  ScalarAccessVirtualEntry ScalarAccessExecuteStore ScalarAccessActiveStore
  ScalarAccessWriteBytes ScalarAccessPmaRangeComposition ScalarAccessRetiredMacro
  RamChunks StoreBuffer TryStepSuccess HartStateEquiv ScalarAccessRetiredState.
From RocqVMProofs.SailEquiv Require Import ScalarAccessMacroObservation BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_store_payload_agrees w (source : word64) :
  bv_to_little_endian (width_bytes_Z w) 8 (bv_unsigned (scalar_store_payload w source)) =
  word_to_le_bytes w source.
Proof.
  assert (Hwidth : 0 < width_bytes_Z w) by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
  unfold scalar_store_payload, word_to_le_bytes.
  replace (width_bytes_Z w * 8 - 1) with (8 * (0 + 1) * width_bytes_Z w - 1) by ring.
  change (bv_to_little_endian (width_bytes_Z w) 8
    (bv_unsigned (autocast (@subrange_vec_dec (8 * 8) source
      (8 * (0 + 1) * width_bytes_Z w - 1) (8 * 0 * width_bytes_Z w)) :
      mword (8 * width_bytes_Z w))) =
    bv_to_little_endian (width_bytes_Z w) 8 (bv_unsigned source)).
  rewrite (scalar_write_subrange_extract 8 (width_bytes_Z w) 0 source) by exact Hwidth.
  change (Z.to_N (8 * 0 * width_bytes_Z w)) with 0%N.
  rewrite bv_extract_0_unsigned.
  unfold bv_wrap, bv_modulus.
  rewrite Z2N.id by lia.
  replace (8 * width_bytes_Z w) with (width_bytes_Z w * 8) by ring.
  pose proof (bv_to_little_endian_to_bv (width_bytes_Z w) 8
    (bv_to_little_endian (width_bytes_Z w) 8 (bv_unsigned source))) as Hbytes.
  rewrite little_endian_to_bv_to_little_endian in Hbytes by lia.
  apply Hbytes. now rewrite length_bv_to_little_endian, Z2Nat.id by lia.
Qed.

Theorem scalar_store_macro_from_virtual `{FloatOps} bcfg cfg translate irqs mtime h
    s s_irq fetched addressed body_out rom ram fetched_ram before_drains final_ram
    step_no exit_wait w (imm : mword 12) (rs1 rs2 : reg_id) ai reentrant raw
    tlb1 ic1 tlb2 buffer fetch_bus data_bus irq_trace interrupt_trace reenter_trace
    fetch_trace info_trace address_trace write_trace :
  let handle := sail_scalar_physical_effects bcfg in
  let bus := ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg) in
  let mem := mkSailPhysicalMemory rom ram in
  let fetched_mem := mkSailPhysicalMemory rom fetched_ram in
  let final_mem := mkSailPhysicalMemory rom final_ram in
  let width := width_bytes_Z w in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let source := read_xreg h rs2 in
  let bytes := word_to_le_bytes w source in
  let payload := scalar_store_payload w source in
  let body_in := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let h_body := set_sbuf (set_icache (set_tlb h tlb2) ic1) [] in
  let h_ret := retire_to (set_sbuf (set_icache (set_tlb h tlb2) ic1) buffer)
    (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf h_ret [] in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_sbuf h = [] ->
  fetch_instr_using translate cfg h fetch_bus
    (FetchOk 4 raw (Some (I_Store w rs1 rs2 (sext64 imm))) tlb1 ic1) ->
  store_scalar_using translate cfg (hart_csr h) (hart_priv h) (hart_sbuf h) tlb1
    va w bytes data_bus (StoreOk buffer tlb2) ->
  bus_txns_step bus fetch_bus ram fetched_ram ->
  bus_txns_step bus data_bus fetched_ram before_drains ->
  bus_txns_step bus (scalar_drain_txns buffer) before_drains final_ram ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) irq_trace ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) None (sample_retirement_state s_irq, mem) interrupt_trace ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) reentrant
    (sample_retirement_state s_irq, mem) reenter_trace ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state s_irq, mem)
    (ST.F_Base (encode_store w imm rs1 rs2)) (fetched, fetched_mem) fetch_trace ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  R_xregs h body_in ->
  sail_run handle (Sail.default_access_info (ST.Store ST.Data))
    (body_in, fetched_mem) ai (body_in, fetched_mem) info_trace ->
  sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.sign_extend' 64 imm)
      (ST.Store ST.Data) ai width)
    (body_in, fetched_mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va))
    (addressed, fetched_mem) address_trace ->
  sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) width payload (ST.Store ST.Data)
      ai false false false)
    (addressed, fetched_mem) (Values.Ok true) (body_out, final_mem) write_trace ->
  R_xregs h body_out ->
  sail_nextpc body_out = bv_add_Z (hart_pc h) 4 ->
  ST.register_lookup SailPostlude.sail_hart_state_reg body_out = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg body_out = None ->
  exists trace,
    hart_labeled_macro_step translate cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired ((fetch_bus ++ data_bus) ++ scalar_drain_txns buffer))
      h_final final_ram /\
    sail_macro_step handle step_no exit_wait (fun _ => true) s mem false
      (tick_clock_state (successful_try_step_state body_out)) final_mem trace /\
    R_pc h_final (tick_clock_state (successful_try_step_state body_out)) /\
    R_xregs h_final (tick_clock_state (successful_try_step_state body_out)) /\
    (R_hart h_body body_out ->
      clock_gate body_out (ST.register_lookup sail_priv_reg body_out) =
        negb (bv_bit (csr_mcountinhibit (hart_csr h_body)) 0) ->
      ST.register_lookup sail_minstret_increment_reg body_out =
        negb (bv_bit (csr_mcountinhibit (hart_csr h_body)) 2) ->
      R_hart h_final (tick_clock_state (successful_try_step_state body_out))) /\
    (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
     sail_macro_observes_hart_outcome handle step_no exit_wait s mem false trace HRetired).
Proof.
  intros handle bus mem fetched_mem final_mem width va source bytes payload body_in h_body h_ret h_final
    Hwait Hpending Hempty Hsrcfetch Hsrcstore Hfetchbus Hdatabus Hdrain
    Hirq Hactive Hinterrupt Hreenter Hfetch Hlanding Hx_in Hinfo Haddr Hwrite Hx_out Hnext
    Hafter Hno_trigger.
  destruct (sail_rX_bits_runs reject_effects body_in rs2) as [source_trace Hsource].
  rewrite <- (Hx_in rs2) in Hsource.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg fetched_mem _ _ _ _ _ _ Hsource) as Hsource_board.
  assert (Hexpl : sail_run handle
    (Sail.vmem_write_explicit (ST.Regidx rs1) (Sail.sign_extend' 64 imm) width payload
      (ST.Store ST.Data) ai false false false)
    (body_in, fetched_mem) (Values.Ok true) (body_out, final_mem) (address_trace ++ write_trace)).
  { eapply sail_vmem_write_explicit_success;
      [intros T e [regs mem']; reflexivity | exact Haddr | exact Hwrite]. }
  destruct (sail_execute_store_from_access_info handle imm (ST.Regidx rs1) (ST.Regidx rs2)
    w source true (body_in, fetched_mem) (body_in, fetched_mem) (body_out, final_mem)
    source_trace info_trace (address_trace ++ write_trace) ai Hsource_board Hinfo Hexpl)
    as (texec & Hexec & _).
  destruct (sail_run_hart_active_scalar_store bcfg (sample_retirement_state s_irq) mem
    fetched fetched_mem body_out final_mem step_no w imm rs1 rs2 reentrant
    interrupt_trace reenter_trace fetch_trace texec Hinterrupt Hreenter Hfetch Hlanding Hexec)
    as [tbody Hbody].
  destruct (sail_scalar_macro_retired_from_active bcfg step_no exit_wait s mem s_irq body_out final_mem
    _ irq_trace tbody Hirq Hactive Hbody Hafter Hno_trigger) as [trace Hmacro].
  exists trace. split.
  - change (hart_labeled_macro_step translate cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired
        (hart_event_txns (HBus (fetch_bus ++ data_bus)) ++ map drain_txn (hart_sbuf h_ret)))
      (set_sbuf h_ret []) final_ram).
    eapply LabeledMacro with (event := HBus (fetch_bus ++ data_bus)) (h1 := h_ret) (b1 := before_drains).
    + exact Hempty.
    + apply LabeledBoundaryBus. eapply StepUsing_Store; eassumption.
    + eapply bus_txns_step_append; eassumption.
    + exact Hdrain.
  - split; [exact Hmacro | split].
    + unfold R_pc, successful_try_step_state.
      change (bv_add_Z (hart_pc h) 4 = sail_pc
        (SailPostlude.account_dispatch_state true (put_sail_pc body_out (sail_nextpc body_out)))).
      rewrite SailPostlude.account_dispatch_preserves_pc, sail_pc_put_pc.
      now rewrite Hnext.
    + split.
      * intro reg. unfold successful_try_step_state.
        change (read_xreg h reg = sail_xread
          (SailPostlude.account_dispatch_state true (put_sail_pc body_out (sail_nextpc body_out))) reg).
        rewrite SailPostlude.account_dispatch_preserves_xread, pc_write_preserves_xread.
        apply Hx_out.
      * split.
        -- intros Hbody_relation Hcycle Hretire.
           change (R_hart (retire_to h_body (bv_add_Z (hart_pc h) 4))
             (tick_clock_state (successful_try_step_state body_out))).
           rewrite <- Hnext.
           now apply scalar_retire_to_hart_agrees.
        -- intro Hinitial.
           eapply sail_scalar_macro_observes_active; try eassumption.
           rewrite Hinitial. reflexivity.
Qed.
