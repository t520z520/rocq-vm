(** * Software-owned interrupt bits across successful scalar RAM steps *)
From Stdlib Require Import ZArith Lia.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge FenceEquiv
  ClockBridge TryStepSuccess XRegBridge ScalarAccessLoadState
  IrqEquivSourceMipBridge IrqEquivSelect IrqEquivUpdateFull SailIrqUpdate
  ScalarAccessUpdateMip ScalarAccessBoardPostlude.

Open Scope Z_scope.

Lemma scalar_software_mip_frame_of_boundary cs irqs mtime s :
  source_sail_mip_boundary cs irqs mtime s ->
  six_irq_mask (sail_mip_raw s) ->
  scalar_mip_software_frame cs s.
Proof.
  intros Hboundary Hmask. constructor.
  - exact (ssmb_raw_ssip _ _ _ _ Hboundary).
  - exact (ssmb_raw_seip _ _ _ _ Hboundary).
  - intro Hstce. rewrite (ssmb_raw_stip _ _ _ _ Hboundary), Hstce. reflexivity.
  - exact (ssmb_raw_meip _ _ _ _ Hboundary).
  - exact Hmask.
Qed.

Lemma scalar_software_mip_frame_congr cs cs' s s' :
  csr_mip_sw cs' = csr_mip_sw cs ->
  sstc_enabled cs' = sstc_enabled cs ->
  sail_mip_raw s' = sail_mip_raw s ->
  scalar_mip_software_frame cs s ->
  scalar_mip_software_frame cs' s'.
Proof. intros Hsw Hstce Hraw [Hssip Hseip Hstip Hmeip Hmask]. constructor; now rewrite Hraw, ?Hsw, ?Hstce. Qed.

Local Lemma scalar_ram_body_preserves_sampled_mip s_irq fetched translated :
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state s_irq)) ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated =
    ST.register_lookup r (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4))) ->
  sail_mip_raw translated = sail_mip_raw s_irq.
Proof.
  intros Hfetch Htranslate. unfold sail_mip_raw.
  rewrite Htranslate by discriminate. unfold put_sail_nextpc.
  rewrite register_lookup_set_other by reflexivity.
  rewrite Hfetch by discriminate. now rewrite sample_retirement_lookup_other by reflexivity.
Qed.

Local Lemma scalar_successful_clock_preserves_mip s :
  sail_mip_raw (tick_clock_state (successful_try_step_state s)) = sail_mip_raw s.
Proof.
  unfold sail_mip_raw.
  rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
  reflexivity.
Qed.

Theorem scalar_ram_store_preserves_software_mip cs s_irq fetched translated :
  scalar_mip_software_frame cs s_irq ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state s_irq)) ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated =
    ST.register_lookup r (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4))) ->
  scalar_mip_software_frame (bump_counters true cs)
    (tick_clock_state (successful_try_step_state translated)).
Proof.
  intros Hsoftware Hfetch Htranslate.
  eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq); [reflexivity|reflexivity| |exact Hsoftware].
  rewrite scalar_successful_clock_preserves_mip.
  eapply scalar_ram_body_preserves_sampled_mip; eassumption.
Qed.

Theorem scalar_ram_load_preserves_software_mip cs s_irq fetched translated rd value :
  scalar_mip_software_frame cs s_irq ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state s_irq)) ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated =
    ST.register_lookup r (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4))) ->
  scalar_mip_software_frame (bump_counters true cs)
    (tick_clock_state (successful_try_step_state (sail_xwrite translated rd value))).
Proof.
  intros Hsoftware Hfetch Htranslate.
  eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq); [reflexivity|reflexivity| |exact Hsoftware].
  rewrite scalar_successful_clock_preserves_mip.
  rewrite <- (scalar_ram_body_preserves_sampled_mip s_irq fetched translated Hfetch Htranslate).
  unfold sail_mip_raw, r_mip.
  apply sail_xwrite_lookup_other_number. cbn [ST.num_of_register_bitvector_64]. lia.
Qed.
