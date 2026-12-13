From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart Decode FloatOps IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailWordOps Bitfield RamChunks BareFetch FetchWordAgreement SailFetchControl
  SailFetchPhysical SailBareTranslate SailCheckedRamRead PCBridge ClockBridge
  RamReadAdapter JumpAlignment DecodedBaseALU RvcDecode RvcFetch RvcComposition
  RvcFullComposition RvcFetchPhysical2 RvcFetchBaseHalfwordPC
  RvcHalfwordComposition RvcBaseHalfwordComposition ActiveOpImm
  HalfwordJumpComposition HalfwordJumpCompositionJalr HalfwordBranchComposition
  JumpComposition UpperBranchComposition DecodeEquiv_Jump DecodeEquiv_Branch
  ExecEquiv_Branch XRegBridge SailPostlude SailMacro TryStepSuccess SeqMacro StoreBuffer
  SailIrqUpdate.

Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Move the halfword fetch profile through the quiescent/sample state. *)
(* ------------------------------------------------------------------ *)

Local Lemma halfword_fetch_profile_setup_jump base size s pc r rhi :
  sail_bare_halfword_fetch_profile base size s pc r rhi ->
  sail_bare_halfword_fetch_profile base size
    (sample_retirement_state (quiescent_irq_state s)) pc r rhi.
Proof.
  intros [Hpriv Hrlo Hrhi Hmod Hnowrap Hclint Hsig Hhtif
    Hmlow Hexeclow Hmhigh Hexechigh Hpmp].
  constructor; try assumption;
    unfold quiescent_irq_state;
    rewrite ?sample_retirement_lookup_other,
      ?SailIrqUpdate.update_mip_state_lookup_other by reflexivity;
    assumption.
Qed.

Local Lemma halfword_pc_bit0_jump (pc : word64) :
  Z.rem (bv_unsigned pc) 4 = 2 -> bv_bit pc 0 = false.
Proof.
  intro Hrem.
  assert (Hmod : bv_unsigned pc mod 4 = 2).
  { rewrite Z.rem_mod_nonneg in Hrem
      by (pose proof (bv_unsigned_in_range 64 pc); lia).
    exact Hrem. }
  unfold bv_bit. cbn [Z.of_N].
  rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 2 0) by lia.
  change (2 ^ 2) with 4. rewrite Hmod. reflexivity.
Qed.

Local Lemma jal_encoded_target_bit0_pc2 h (imm20 : bv 20) :
  Z.rem (bv_unsigned (hart_pc h)) 4 = 2 ->
  @access_vec_dec 64 (jump_target h (bv_concat 21 imm20 (Z_to_bv 1 0))) 0 =
    Z_to_bv 1 0.
Proof.
  intro Hpc.
  rewrite Z.rem_mod_nonneg in Hpc by
    (pose proof (bv_unsigned_in_range 64 (hart_pc h)); lia).
  assert (Hpc' : bv_wrap 1 (bv_unsigned (hart_pc h)) = 0).
  { change (bv_unsigned (hart_pc h) mod 2 = 0).
    pose proof (Z.div_mod (bv_unsigned (hart_pc h)) 4 ltac:(lia)) as Hd.
    rewrite Hpc in Hd.
    replace (bv_unsigned (hart_pc h))
      with ((2 * (bv_unsigned (hart_pc h) / 4) + 1) * 2) by lia.
    apply Z.mod_mul. lia. }
  set (imm := bv_concat 21 imm20 (Z_to_bv 1 0)).
  assert (Himm : bv_wrap 1 (bv_unsigned imm) = 0).
  { unfold imm. rewrite (concat_unsigned_add 20 1).
    change ((bv_unsigned imm20 * 2 + 0) mod 2 = 0).
    rewrite Z.add_0_r. apply Z.mod_mul. lia. }
  assert (Hsigned : bv_wrap 1 (bv_signed imm) = 0).
  { unfold bv_signed, bv_swrap.
    rewrite <- (bv_wrap_sub_idemp_l 1).
    rewrite (bv_wrap_bv_wrap 1 21) by lia.
    rewrite bv_wrap_sub_idemp_l, Z.add_simpl_r. exact Himm. }
  change (bv_extract 0 1 (jump_target h imm) = Z_to_bv 1 0).
  unfold jump_target, sext64.
  apply bv_eq. rewrite bv_extract_0_unsigned, bv_add_unsigned.
  rewrite (bv_wrap_bv_wrap 1 64) by lia.
  rewrite bv_sign_extend_unsigned.
  rewrite <- (bv_wrap_add_idemp 1).
  rewrite (bv_wrap_bv_wrap 1 64) by lia.
  now rewrite Hpc', Hsigned.
Qed.

Local Lemma branch_encoded_target_bit0_pc2 h (imm12 : bv 12) :
  Z.rem (bv_unsigned (hart_pc h)) 4 = 2 ->
  @access_vec_dec 64 (branch_target h (bv_concat 13 imm12 (Z_to_bv 1 0))) 0 =
    Z_to_bv 1 0.
Proof.
  intro Hpc.
  rewrite Z.rem_mod_nonneg in Hpc by
    (pose proof (bv_unsigned_in_range 64 (hart_pc h)); lia).
  assert (Hpc' : bv_wrap 1 (bv_unsigned (hart_pc h)) = 0).
  { change (bv_unsigned (hart_pc h) mod 2 = 0).
    pose proof (Z.div_mod (bv_unsigned (hart_pc h)) 4 ltac:(lia)) as Hd.
    rewrite Hpc in Hd.
    replace (bv_unsigned (hart_pc h))
      with ((2 * (bv_unsigned (hart_pc h) / 4) + 1) * 2) by lia.
    apply Z.mod_mul. lia. }
  set (imm := bv_concat 13 imm12 (Z_to_bv 1 0)).
  assert (Himm : bv_wrap 1 (bv_unsigned imm) = 0).
  { unfold imm. rewrite (concat_unsigned_add 12 1).
    change ((bv_unsigned imm12 * 2 + 0) mod 2 = 0).
    rewrite Z.add_0_r. apply Z.mod_mul. lia. }
  assert (Hsigned : bv_wrap 1 (bv_signed imm) = 0).
  { unfold bv_signed, bv_swrap.
    rewrite <- (bv_wrap_sub_idemp_l 1).
    rewrite (bv_wrap_bv_wrap 1 13) by lia.
    rewrite bv_wrap_sub_idemp_l, Z.add_simpl_r. exact Himm. }
  change (bv_extract 0 1 (branch_target h imm) = Z_to_bv 1 0).
  unfold branch_target, sext64.
  apply bv_eq. rewrite bv_extract_0_unsigned, bv_add_unsigned.
  rewrite (bv_wrap_bv_wrap 1 64) by lia.
  rewrite bv_sign_extend_unsigned.
  rewrite <- (bv_wrap_add_idemp 1).
  rewrite (bv_wrap_bv_wrap 1 64) by lia.
  now rewrite Hpc', Hsigned.
Qed.

(* ------------------------------------------------------------------ *)
(* Full JALR at PC = 2 mod 4.  JALR clears target bit 0, so no extra    *)
(* target-alignment premise is needed.                                 *)
(* ------------------------------------------------------------------ *)

Corollary jump_bare_quiescent_macro_full_jalr_halfword_pc2 `{FloatOps}
    cfg irqs mtime h s base size ram step_no exit_wait
    (imm12 : bv 12) (rs1 rd : reg_id) r rhi :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  ram_word32 ram pc = encode_jalr imm12 rs1 rd ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) (bv_add_Z pc 2) ->
  sail_misa_c_enabled s ->
  sail_bare_halfword_fetch_profile base size s pc r rhi ->
  exists ic s' tr,
    let h' := retire_jalr h imm12 rs1 rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hwait Hint pc Hword Hbare Hp0 Hp1 Hcm Hprof.
  pose proof (halfword_fetch_profile_setup_jump base size s pc r rhi Hprof)
    as Hprof0.
  destruct Hprof0 as [Hpriv0 Hrlo0 Hrhi0 Hmod0 Hnowrap0 Hclint0 Hsig0
    Hhtif0 Hmlow0 Hexeclow0 Hmhigh0 Hexechigh0 Hpmp0].
  set (s0 := sample_retirement_state (quiescent_irq_state s)).
  assert (Hpc0 : sail_pc s0 = pc).
  { destruct Hinit as [Hpc _]. unfold R_pc in Hpc.
    unfold s0, quiescent_irq_state, sail_pc.
    rewrite sample_retirement_lookup_other,
      SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
    symmetry. exact Hpc. }
  assert (Hnc : is_compressed (ram_half ram pc) = false).
  { apply ram_word32_not_compressed. unfold pc in *. rewrite Hword.
    apply encode_jalr_low_two. }
  assert (Hvm : decode32 (ram_word32 ram pc) =
      Some (I_JALR rd rs1 (sext64 imm12))).
  { unfold pc in *. rewrite Hword. apply vm_decode_jalr. }
  assert (Hsail : Sail.ext_decode (ram_word32 ram pc) =
      ST.returnM (ST.JALR (imm12, ST.Regidx rs1, ST.Regidx rd))).
  { unfold pc in *. rewrite Hword. apply sail_decode_jalr. }
  assert (Halign : bv_bit pc 0 = false)
    by (apply halfword_pc_bit0_jump; exact Hmod0).
  assert (Hcm0 : sail_misa_c_enabled s0).
  { unfold s0. apply sail_misa_c_enabled_sample, sail_misa_c_enabled_quiescent.
    exact Hcm. }
  assert (Hfetch : exists tf,
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s0, ram) (ST.F_Base (ram_word32 ram pc)) (s0, ram) tf).
  { pose proof (sail_fetch_base_halfword_bare_machine_physical
      base size s0 ram r rhi) as Hfb.
    rewrite Hpc0 in Hfb.
    apply Hfb.
    - exact Hpriv0.
    - exact Hcm0.
    - exact Hrlo0.
    - exact Hmod0.
    - exact Hnowrap0.
    - exact Hclint0.
    - exact Hsig0.
    - exact Hhtif0.
    - exact Hmlow0.
    - exact Hexeclow0.
    - exact Hpmp0.
    - exact Hrhi0.
    - exact Hmhigh0.
    - exact Hexechigh0.
    - exact Hnc. }
  eapply (jump_bare_quiescent_macro_jalr_halfword cfg irqs mtime h s
    base size ram step_no exit_wait imm12 rs1 rd
    Hinit Hirq Hempty Hwait Hint).
  - exact Hnc.
  - exact Hvm.
  - exact Hsail.
  - exact Halign.
  - exact Hbare.
  - exact Hp0.
  - exact Hp1.
  - exact Hrlo0.
  - exact Hrhi0.
  - exact Hcm.
  - exact Hfetch.
Qed.

(* ------------------------------------------------------------------ *)
(* Full JAL at PC = 2 mod 4.  The encoded target low bit is still zero, *)
(* now using the PC=2-mod-4 alignment fact rather than 4-byte alignment *)
(* ------------------------------------------------------------------ *)

Corollary jump_bare_quiescent_macro_full_jal_halfword_pc2 `{FloatOps}
    cfg irqs mtime h s base size ram step_no exit_wait
    (imm20 : bv 20) (rd : reg_id) r rhi :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  ram_word32 ram pc = encode_jal imm20 rd ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) (bv_add_Z pc 2) ->
  sail_misa_c_enabled s ->
  sail_bare_halfword_fetch_profile base size s pc r rhi ->
  exists ic s' tr,
    let h' := retire_jal h (bv_concat 21 imm20 (Z_to_bv 1 0)) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hwait Hint pc Hword Hbare Hp0 Hp1 Hcm Hprof.
  pose proof (halfword_fetch_profile_setup_jump base size s pc r rhi Hprof)
    as Hprof0.
  destruct Hprof0 as [Hpriv0 Hrlo0 Hrhi0 Hmod0 Hnowrap0 Hclint0 Hsig0
    Hhtif0 Hmlow0 Hexeclow0 Hmhigh0 Hexechigh0 Hpmp0].
  set (s0 := sample_retirement_state (quiescent_irq_state s)).
  assert (Hpc0 : sail_pc s0 = pc).
  { destruct Hinit as [Hpc _]. unfold R_pc in Hpc.
    unfold s0, quiescent_irq_state, sail_pc.
    rewrite sample_retirement_lookup_other,
      SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
    symmetry. exact Hpc. }
  assert (Hnc : is_compressed (ram_half ram pc) = false).
  { apply ram_word32_not_compressed. unfold pc in *. rewrite Hword.
    apply encode_jal_low_two. }
  assert (Hvm : decode32 (ram_word32 ram pc) =
      Some (I_JAL rd (sext64 (bv_concat 21 imm20 (Z_to_bv 1 0))))).
  { unfold pc in *. rewrite Hword. apply vm_decode_jal. }
  assert (Hsail : Sail.ext_decode (ram_word32 ram pc) =
      ST.returnM (ST.JAL (bv_concat 21 imm20 (Z_to_bv 1 0), ST.Regidx rd))).
  { unfold pc in *. rewrite Hword. apply sail_decode_jal. }
  assert (Halign : bv_bit pc 0 = false)
    by (apply halfword_pc_bit0_jump; exact Hmod0).
  assert (Hcm0 : sail_misa_c_enabled s0).
  { unfold s0. apply sail_misa_c_enabled_sample, sail_misa_c_enabled_quiescent.
    exact Hcm. }
  assert (Hfetch : exists tf,
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s0, ram) (ST.F_Base (ram_word32 ram pc)) (s0, ram) tf).
  { pose proof (sail_fetch_base_halfword_bare_machine_physical
      base size s0 ram r rhi) as Hfb.
    rewrite Hpc0 in Hfb.
    apply Hfb.
    - exact Hpriv0.
    - exact Hcm0.
    - exact Hrlo0.
    - exact Hmod0.
    - exact Hnowrap0.
    - exact Hclint0.
    - exact Hsig0.
    - exact Hhtif0.
    - exact Hmlow0.
    - exact Hexeclow0.
    - exact Hpmp0.
    - exact Hrhi0.
    - exact Hmhigh0.
    - exact Hexechigh0.
    - exact Hnc. }
  eapply (jump_bare_quiescent_macro_jal_halfword cfg irqs mtime h s
    base size ram step_no exit_wait (bv_concat 21 imm20 (Z_to_bv 1 0)) rd
    Hinit Hirq Hempty Hwait Hint).
  - exact Hnc.
  - exact Hvm.
  - exact Hsail.
  - exact Halign.
  - exact Hbare.
  - exact Hp0.
  - exact Hp1.
  - exact Hrlo0.
  - exact Hrhi0.
  - apply jal_encoded_target_bit0_pc2. exact Hmod0.
  - exact Hcm.
  - exact Hfetch.
Qed.

(* ------------------------------------------------------------------ *)
(* Full branch at PC = 2 mod 4, with the target-bit proof derived from *)
(* the same halfword PC alignment.                                     *)
(* ------------------------------------------------------------------ *)

Corollary branch_bare_quiescent_macro_full_halfword_pc2 `{FloatOps}
    cfg irqs mtime h s base size ram step_no exit_wait
    (imm12 : bv 12) (rs1 rs2 : reg_id) (op : ST.bop) r rhi :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  ram_word32 ram pc = encode_branch op imm12 rs1 rs2 ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) (bv_add_Z pc 2) ->
  sail_misa_c_enabled s ->
  sail_bare_halfword_fetch_profile base size s pc r rhi ->
  exists ic s' tr,
    let h' := retire_branch h (bv_concat 13 imm12 (Z_to_bv 1 0))
      rs1 rs2 op (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hwait Hint pc Hword Hbare Hp0 Hp1 Hcm Hprof.
  pose proof (halfword_fetch_profile_setup_jump base size s pc r rhi Hprof)
    as Hprof0.
  destruct Hprof0 as [Hpriv0 Hrlo0 Hrhi0 Hmod0 Hnowrap0 Hclint0 Hsig0
    Hhtif0 Hmlow0 Hexeclow0 Hmhigh0 Hexechigh0 Hpmp0].
  set (s0 := sample_retirement_state (quiescent_irq_state s)).
  assert (Hpc0 : sail_pc s0 = pc).
  { destruct Hinit as [Hpc _]. unfold R_pc in Hpc.
    unfold s0, quiescent_irq_state, sail_pc.
    rewrite sample_retirement_lookup_other,
      SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
    symmetry. exact Hpc. }
  assert (Hnc : is_compressed (ram_half ram pc) = false).
  { apply ram_word32_not_compressed. unfold pc in *. rewrite Hword.
    apply encode_branch_low_two. }
  assert (Hvm : decode32 (ram_word32 ram pc) =
      Some (I_Branch (vm_bop op) rs1 rs2
        (sext64 (bv_concat 13 imm12 (Z_to_bv 1 0))))).
  { unfold pc in *. rewrite Hword. apply vm_decode_branch. }
  assert (Hsail : Sail.ext_decode (ram_word32 ram pc) =
      ST.returnM (ST.BTYPE (bv_concat 13 imm12 (Z_to_bv 1 0),
        ST.Regidx rs2, ST.Regidx rs1, op))).
  { unfold pc in *. rewrite Hword. apply sail_decode_branch. }
  assert (Halign : bv_bit pc 0 = false)
    by (apply halfword_pc_bit0_jump; exact Hmod0).
  assert (Hcm0 : sail_misa_c_enabled s0).
  { unfold s0. apply sail_misa_c_enabled_sample, sail_misa_c_enabled_quiescent.
    exact Hcm. }
  assert (Hfetch : exists tf,
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s0, ram) (ST.F_Base (ram_word32 ram pc)) (s0, ram) tf).
  { pose proof (sail_fetch_base_halfword_bare_machine_physical
      base size s0 ram r rhi) as Hfb.
    rewrite Hpc0 in Hfb.
    apply Hfb.
    - exact Hpriv0.
    - exact Hcm0.
    - exact Hrlo0.
    - exact Hmod0.
    - exact Hnowrap0.
    - exact Hclint0.
    - exact Hsig0.
    - exact Hhtif0.
    - exact Hmlow0.
    - exact Hexeclow0.
    - exact Hpmp0.
    - exact Hrhi0.
    - exact Hmhigh0.
    - exact Hexechigh0.
    - exact Hnc. }
  eapply (branch_bare_quiescent_macro_halfword cfg irqs mtime h s
    base size ram step_no exit_wait (bv_concat 13 imm12 (Z_to_bv 1 0))
    rs1 rs2 op Hinit Hirq Hempty Hwait Hint).
  - exact Hnc.
  - exact Hvm.
  - exact Hsail.
  - exact Halign.
  - exact Hbare.
  - exact Hp0.
  - exact Hp1.
  - exact Hrlo0.
  - exact Hrhi0.
  - intros _. apply branch_encoded_target_bit0_pc2. exact Hmod0.
  - intros _. exact Hcm.
  - exact Hfetch.
Qed.
