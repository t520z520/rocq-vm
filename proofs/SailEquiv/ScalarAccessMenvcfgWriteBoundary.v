(** * Configuration and sampled STIP after a machine menvcfg write *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate
  IrqEquivTimer IrqEquivSelect IrqEquivSourceMipBridge ScalarAccessUpdateMip
  ScalarAccessBoardControls ScalarAccessBoardClockProfile ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessMenvcfgWriteMask HartStateEquiv MachineRegisterEquiv ClockBridge.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_menvcfg_write_preserves_sv39_controls ram_size s value :
  scalar_exact_board_sv39_controls ram_size s ->
  scalar_exact_board_sv39_controls ram_size
    (ST.register_set scalar_menvcfg_reg (bv_and value menvcfg_writable_mask) s).
Proof.
  intros [Hpma Hhtif Hukte _ _]. constructor.
  - rewrite register_lookup_set_other by reflexivity. exact Hpma.
  - rewrite register_lookup_set_other by reflexivity. exact Hhtif.
  - rewrite register_lookup_set_other by reflexivity. exact Hukte.
  - change (Sail._get_MEnvcfg_SSE
      (ST.register_lookup scalar_menvcfg_reg
        (ST.register_set scalar_menvcfg_reg (bv_and value menvcfg_writable_mask) s)) =
      MachineWord.N_to_word 1 0).
    rewrite register_lookup_set_same, scalar_menvcfg_source_mask_fields.
    destruct (bv_bit value 0), (bv_bit value 63); apply bv_eq; vm_compute; reflexivity.
  - change (Sail._get_MEnvcfg_PBMTE
      (ST.register_lookup scalar_menvcfg_reg
        (ST.register_set scalar_menvcfg_reg (bv_and value menvcfg_writable_mask) s)) =
      MachineWord.N_to_word 1 0).
    rewrite register_lookup_set_same, scalar_menvcfg_source_mask_fields.
    destruct (bv_bit value 0), (bv_bit value 63); apply bv_eq; vm_compute; reflexivity.
Qed.

Theorem scalar_menvcfg_write_preserves_clock_filters s value :
  scalar_board_clock_filters_clear s ->
  scalar_board_clock_filters_clear
    (ST.register_set scalar_menvcfg_reg (bv_and value menvcfg_writable_mask) s).
Proof.
  intros [Hcycle Hretire]. split;
    rewrite register_lookup_set_other by reflexivity; assumption.
Qed.

Theorem scalar_menvcfg_control_frame_requires_unchanged s value :
  scalar_board_controls_preserved s
    (ST.register_set scalar_menvcfg_reg (bv_and value menvcfg_writable_mask) s) ->
  bv_and value menvcfg_writable_mask = ST.register_lookup scalar_menvcfg_reg s.
Proof.
  intro Hframe.
  assert (Hin : In scalar_menvcfg_reg scalar_board_control_registers).
  { unfold scalar_menvcfg_reg, scalar_board_control_registers. cbn. tauto. }
  specialize (Hframe scalar_menvcfg_reg Hin).
  now rewrite register_lookup_set_same in Hframe.
Qed.

Theorem scalar_menvcfg_write_sampled_stip_frame cs cs' irqs mtime s value :
  csr_write cs PrivM scalar_menvcfg_addr value = Some cs' ->
  source_sail_mip_boundary cs irqs mtime s ->
  six_irq_mask (sail_mip_raw s) ->
  scalar_mip_software_frame (csr_latch_stip_on_stce_disable scalar_menvcfg_addr mtime cs cs')
    (ST.register_set scalar_menvcfg_reg (bv_and value menvcfg_writable_mask) s).
Proof.
  intros Hwrite Hsample Hsupported.
  set (after := csr_latch_stip_on_stce_disable scalar_menvcfg_addr mtime cs cs').
  set (updated := ST.register_set scalar_menvcfg_reg (bv_and value menvcfg_writable_mask) s).
  assert (Hraw : sail_mip_raw updated = sail_mip_raw s).
  { unfold sail_mip_raw, updated.
    change (SailBridge.ST.register_lookup (SailBridge.ST.R_bitvector_64 SailBridge.ST.mip)
      (SailBridge.ST.register_set scalar_menvcfg_reg (bv_and value menvcfg_writable_mask) s) =
      SailBridge.ST.register_lookup (SailBridge.ST.R_bitvector_64 SailBridge.ST.mip) s).
    now rewrite register_lookup_set_other by reflexivity. }
  assert (Hsw : csr_mip_sw cs' = csr_mip_sw cs) by (inversion Hwrite; reflexivity).
  assert (Hstce : sstc_enabled after = sstc_enabled cs').
  { unfold after, csr_latch_stip_on_stce_disable, sstc_enabled.
    change (Z.eqb (bv_unsigned scalar_menvcfg_addr) 0x30a) with true.
    cbn [andb].
    destruct (bv_bit (csr_menvcfg cs) 63 && negb (bv_bit (csr_menvcfg cs') 63))%bool;
      reflexivity. }
  assert (Hlatch : csr_mip_sw after =
    if sstc_enabled cs && negb (sstc_enabled cs') then
      bv_set_bit (csr_mip_sw cs) 5
        (bool_decide (bv_unsigned (csr_stimecmp cs) <= bv_unsigned mtime))
    else csr_mip_sw cs).
  { unfold after, csr_latch_stip_on_stce_disable.
    change (Z.eqb (bv_unsigned scalar_menvcfg_addr) 0x30a) with true.
    cbn [andb]. rewrite <- Hsw.
    destruct (sstc_enabled cs && negb (sstc_enabled cs'))%bool; reflexivity. }
  constructor.
  - rewrite Hraw, Hlatch.
    destruct (sstc_enabled cs && negb (sstc_enabled cs'))%bool;
      [rewrite bv_set_bit_other64 by lia|]; exact (ssmb_raw_ssip _ _ _ _ Hsample).
  - rewrite Hraw, Hlatch.
    destruct (sstc_enabled cs && negb (sstc_enabled cs'))%bool;
      [rewrite bv_set_bit_other64 by lia|]; exact (ssmb_raw_seip _ _ _ _ Hsample).
  - intro Hclear. rewrite Hstce in Hclear.
    rewrite Hraw, Hlatch, Hclear, (ssmb_raw_stip _ _ _ _ Hsample),
      (ssmb_stimecmp_compare _ _ _ _ Hsample).
    destruct (sstc_enabled cs); [symmetry; apply bv_set_bit_same64; lia | reflexivity].
  - rewrite Hraw. exact (ssmb_raw_meip _ _ _ _ Hsample).
  - now rewrite Hraw.
Qed.

(** The software-pending latch is carried by the separate mip frame. *)
Lemma scalar_menvcfg_latch_preserves_hart_relation addr mtime before after h s :
  R_hart (set_csr h after) s ->
  R_hart (set_csr h (csr_latch_stip_on_stce_disable addr mtime before after)) s.
Proof.
  unfold csr_latch_stip_on_stce_disable.
  destruct (Z.eqb (bv_unsigned addr) 0x30a && sstc_enabled before &&
    negb (sstc_enabled after))%bool; [|trivial].
  intros [Hpc Hx Hpriv Hmc Hsc Hextra Hcount Hinhibit Hf Hfcsr Hpmp Hwait Hboundary].
  constructor; try assumption.
  - destruct Hmc; constructor; assumption.
  - destruct Hsc; constructor; assumption.
  - destruct Hextra; constructor; assumption.
  - destruct Hpmp; constructor; assumption.
  - destruct Hboundary; constructor; assumption.
Qed.

Lemma scalar_menvcfg_latch_count addr mtime before after :
  csr_mcountinhibit (csr_latch_stip_on_stce_disable addr mtime before after) =
  csr_mcountinhibit after.
Proof.
  unfold csr_latch_stip_on_stce_disable.
  destruct (_ && _)%bool; reflexivity.
Qed.

Lemma scalar_menvcfg_latch_value addr mtime before after :
  csr_menvcfg (csr_latch_stip_on_stce_disable addr mtime before after) =
  csr_menvcfg after.
Proof.
  unfold csr_latch_stip_on_stce_disable.
  destruct (_ && _)%bool; reflexivity.
Qed.

Lemma scalar_menvcfg_write_sampled_stip_frame_after_clock cs cs' irqs mtime sampled final value :
  csr_write cs PrivM scalar_menvcfg_addr value = Some cs' ->
  source_sail_mip_boundary cs irqs mtime sampled ->
  six_irq_mask (sail_mip_raw sampled) ->
  sail_mip_raw final = sail_mip_raw sampled ->
  scalar_mip_software_frame
    (bump_counters true
      (csr_latch_stip_on_stce_disable scalar_menvcfg_addr mtime cs cs')) final.
Proof.
  intros Hwrite Hsample Hmask Hraw.
  pose proof (scalar_menvcfg_write_sampled_stip_frame
    _ _ _ _ _ _ Hwrite Hsample Hmask) as Hframe.
  destruct Hframe as [Hssip Hseip Hstip Hmeip Hsix].
  assert (Hregister :
    sail_mip_raw (ST.register_set scalar_menvcfg_reg
      (bv_and value menvcfg_writable_mask) sampled) = sail_mip_raw sampled).
  { unfold sail_mip_raw, r_mip. now rewrite register_lookup_set_other by reflexivity. }
  rewrite Hregister in Hssip, Hseip, Hstip, Hmeip, Hsix.
  constructor; rewrite Hraw; assumption.
Qed.
