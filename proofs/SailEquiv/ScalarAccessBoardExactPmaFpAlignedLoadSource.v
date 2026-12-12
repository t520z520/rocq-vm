(** * A reflected floating-point read induces a source instruction step *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus
  HartStateEquiv ScalarAccessDirectTranslationCache ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaFpAlignedLoadBody SailRun FenceEquiv PCBridge
  ClockBridge TryStepSuccess ScalarAccessRetiredState ScalarAccessFpSignState FloatEquiv_Freg
  FloatEquiv_Dirty ScalarAccessSourceRamTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_fp_reflected_load_source_step `{FloatOps}
    h body rom ram fmt rs rd (imm : bv 12) final irqs mtime
    fetch_txns raw fetched_tlb fetched_icache :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  hart_sbuf h = [] ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk 4 raw (Some (I_FLoad fmt rd rs (sext64 imm))) fetched_tlb fetched_icache) ->
  scalar_exact_board_fp_reflected_aligned_load
    (set_icache (set_tlb h fetched_tlb) fetched_icache) body rom ram fmt rs rd imm final ->
  exists data_txns tlb value,
    hart_step_direct_labeled cfg irqs mtime h
      (HRetired, HBus (fetch_txns ++ data_txns))
      (retire_to (write_freg (set_icache (set_tlb h tlb) fetched_icache) rd value)
        (bv_add_Z (hart_pc h) 4)) /\
    R_hart (write_freg (set_icache (set_tlb h tlb) fetched_icache) rd value) (fst final) /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) data_txns ram ram.
Proof.
  intros Hwait Hirq Hfp Hbuffer Hfetch Hreflected.
  destruct Hreflected as (pa & tlb & walk & translated & Htranslation & Hload &
    Hbus & Hsuccess & Hwrite & Hhart & Hmem & Hcache & Hframe).
  eexists _, tlb, _. split.
  - eapply StepUsing_FP_Load; try eassumption.
    rewrite Hbuffer. exact Hload.
  - exact (conj Hhart Hbus).
Qed.

Local Ltac fp_load_fixed_register rd :=
  first [reflexivity |
    let Hr := fresh "Hfreg" in
    pose proof (sail_freg_num_range rd) as Hr;
    cbn [ST.register_beq ST.register_bitvector_64_beq];
    apply Z.eqb_neq;
    cbn [ST.num_of_register_bitvector_64] in *; lia].

Theorem scalar_fp_load_clocked_hart_relation h translated rd value :
  let written := fp_dirty_fd (fp_write_freg translated rd value) in
  R_hart (write_freg h rd value) written ->
  clock_gate translated (ST.register_lookup ClockBridge.sail_priv_reg translated) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0) ->
  ST.register_lookup sail_minstret_increment_reg translated =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2) ->
  R_hart (retire_to (write_freg h rd value) (sail_nextpc translated))
    (tick_clock_state (successful_try_step_state written)).
Proof.
  intros written Hhart Hcycle Hretire.
  assert (Hframe : forall r,
    ST.register_beq r fp_mstatus_reg = false ->
    ST.register_beq r (ST.R_bitvector_64 (sail_freg rd)) = false ->
    ST.register_lookup r written = ST.register_lookup r translated).
  { intros r Hm Hf. unfold written. now apply scalar_fp_write_lookup_other. }
  assert (Hnext : sail_nextpc written = sail_nextpc translated).
  { unfold sail_nextpc. rewrite Hframe by fp_load_fixed_register rd. reflexivity. }
  rewrite <- Hnext.
  apply scalar_retire_to_hart_agrees; [exact Hhart | | |].
  - unfold clock_gate in *. rewrite !Hframe by fp_load_fixed_register rd. exact Hcycle.
  - rewrite Hframe by fp_load_fixed_register rd. exact Hretire.
  - exact (R_hart_no_trigger_index _ _ Hhart).
Qed.

Theorem scalar_exact_board_fp_reflected_load_clocked_step `{FloatOps}
    h body rom ram fmt rs rd (imm : bv 12) final irqs mtime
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
  scalar_exact_board_fp_reflected_aligned_load
    (set_icache (set_tlb h fetched_tlb) fetched_icache) body rom ram fmt rs rd imm final ->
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
  destruct Hreflected as (pa & tlb & walk & translated & Htranslation & Hload &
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
