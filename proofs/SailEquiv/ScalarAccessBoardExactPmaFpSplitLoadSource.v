(** * A reflected split floating-point read induces a clocked source step *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus
  HartStateEquiv ScalarAccessDirectTranslationCache ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaFpSplitLoadBody ScalarAccessBoardExactPmaFpAlignedLoadSource
  SailRun FenceEquiv PCBridge
  ClockBridge TryStepSuccess ScalarAccessRetiredState ScalarAccessFpSignState FloatEquiv_Freg
  FloatEquiv_Dirty ScalarAccessSourceRamTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_fp_reflected_split_load_clocked_step `{FloatOps}
    h body rom ram fmt rs rd (imm : bv 12) first final irqs mtime
    fetch_txns raw fetched_tlb fetched_icache :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  hart_sbuf h = [] ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk 4 raw (Some (I_FLoad fmt rd rs (sext64 imm))) fetched_tlb fetched_icache) ->
  sail_nextpc body = bv_add_Z (hart_pc h) 4 ->
  clock_gate body (ST.register_lookup ClockBridge.sail_priv_reg body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0) ->
  ST.register_lookup sail_minstret_increment_reg body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2) ->
  scalar_exact_board_fp_reflected_split_load
    (set_icache (set_tlb h fetched_tlb) fetched_icache) body rom ram fmt rs rd imm first final ->
  exists data_txns tlb value translated,
    let retired := retire_to (write_freg (set_icache (set_tlb h tlb) fetched_icache) rd value)
      (bv_add_Z (hart_pc h) 4) in
    hart_step_direct_labeled cfg irqs mtime h
      (HRetired, HBus (fetch_txns ++ data_txns)) retired /\
    R_hart retired (tick_clock_state (successful_try_step_state (fst final))) /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) data_txns ram ram /\
    snd final = mkSailPhysicalMemory rom ram /\
    Forall scalar_ram_load_store_success data_txns /\
    R_scalar_direct_translation_cache tlb translated /\
    fst final = fp_dirty_fd (fp_write_freg translated rd value) /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body).
Proof.
  intros Hwait Hirq Hfp Hbuffer Hfetch Hnext Hcycle Hretire Hreflected.
  destruct Hreflected as (pa_low & pa_high & mid_tlb & tlb & walk_low & reads_low & walk_high & reads_high
    & translated & _ & _ & Hload &
    Hbus & Hsuccess & Hwrite & Hhart & Hmem & Hcache & Hframe).
  eexists _, tlb, _, translated. cbn zeta. split.
  - eapply StepUsing_FP_Load; try eassumption.
    rewrite Hbuffer. exact Hload.
  - split; [|exact (conj Hbus (conj Hmem (conj Hsuccess (conj Hcache (conj Hwrite Hframe)))))].
    assert (Hnext_translated : sail_nextpc translated = bv_add_Z (hart_pc h) 4).
    { unfold sail_nextpc in *. now rewrite Hframe by discriminate. }
    rewrite Hwrite, <- Hnext_translated.
    eapply scalar_fp_load_clocked_hart_relation.
    + rewrite <- Hwrite. exact Hhart.
    + unfold clock_gate in *. rewrite !Hframe by discriminate. exact Hcycle.
    + rewrite Hframe by discriminate. exact Hretire.
Qed.
