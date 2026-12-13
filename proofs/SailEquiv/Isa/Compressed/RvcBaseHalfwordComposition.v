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
  RvcHalfwordComposition ActiveOpImm OpImmComposition DecodeEquiv_OpImm
  XRegBridge SailPostlude SailMacro TryStepSuccess SeqMacro StoreBuffer
  SailIrqUpdate HalfwordJumpComposition.

Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Semantic profile for a non-compressed 32-bit fetch starting at a    *)
(* halfword-aligned PC.  Storage is covered per W2 half, PMA is per    *)
(* half, and the second address does not wrap.                         *)
(* ------------------------------------------------------------------ *)

Record sail_bare_halfword_fetch_profile
    (base size : Z) (s : ST.regstate) (pc : word64)
    (r rhi : ST.PMA_Region) : Prop := {
  bhfp_priv_machine : ST.register_lookup sail_priv_reg s = ST.Machine;
  bhfp_range_low : range_contains base size pc W2 = true;
  bhfp_range_high : range_contains base size (bv_add_Z pc 2) W2 = true;
  bhfp_pc_mod4 : Z.rem (bv_unsigned pc) 4 = 2;
  bhfp_no_wrap : bv_unsigned pc + 2 < bv_modulus 64;
  bhfp_non_clint :
    bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
      bv_unsigned pc + 2;
  bhfp_non_sig :
    bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
      bv_unsigned pc + 2;
  bhfp_no_htif :
    ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None;
  bhfp_pma_low :
    Sail.matching_pma_region
      (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
      (ST.Physaddr pc) 2 = Some r;
  bhfp_pma_low_exec : ST.PMA_executable (ST.PMA_Region_attributes r) = true;
  bhfp_pma_high :
    Sail.matching_pma_region
      (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
      (ST.Physaddr (bv_add_Z pc 2)) 2 = Some rhi;
  bhfp_pma_high_exec : ST.PMA_executable (ST.PMA_Region_attributes rhi) = true;
  bhfp_pmp_off : forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0
}.

Local Lemma halfword_fetch_profile_setup base size s pc r rhi :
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

Local Lemma halfword_pc_bit0 (pc : word64) :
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

(* ------------------------------------------------------------------ *)
(* Full base-ALU macro at a halfword PC.  The actual W2+W2 Sail fetch  *)
(* is derived from the semantic profile, and the public base-ALU macro *)
(* consumes that fetch directly.                                       *)
(* ------------------------------------------------------------------ *)

Theorem base_alu_bare_quiescent_macro_halfword `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait c rd r rhi :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  sail_misa_c_enabled s ->
  let pc := hart_pc h in
  let word := ram_word32 ram pc in
  is_compressed (ram_half ram pc) = false ->
  decode32 word = Some (vm_base_alu c rd) ->
  Sail.ext_decode word = ST.returnM (sail_base_alu c rd) ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) (bv_add_Z pc 2) ->
  sail_bare_halfword_fetch_profile base size s pc r rhi ->
  exists ic s' tr,
    let h' := retire_base_alu h c rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hwait Hint Hcm
    pc word Hnc Hvm Hsail Hbare Hp0 Hp1 Hprofile.
  set (s0 := sample_retirement_state (quiescent_irq_state s)).
  pose proof (halfword_fetch_profile_setup base size s pc r rhi Hprofile)
    as Hprof0.
  destruct Hprof0 as [Hpriv0 Hrlo0 Hrhi0 Hmod0 Hnowrap0 Hclint0 Hsig0
    Hhtif0 Hmlow0 Hexeclow0 Hmhigh0 Hexechigh0 Hpmp0].
  assert (Hpc0 : sail_pc s0 = pc).
  { destruct Hinit as [Hpc _]. unfold R_pc in Hpc.
    unfold s0, quiescent_irq_state, sail_pc.
    rewrite sample_retirement_lookup_other,
      SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
    symmetry. exact Hpc. }
  assert (Hcm0 : sail_misa_c_enabled s0).
  { unfold s0. apply sail_misa_c_enabled_sample, sail_misa_c_enabled_quiescent.
    exact Hcm. }
  assert (Hfetch : exists tf,
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s0, ram) (ST.F_Base word) (s0, ram) tf).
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
  assert (Halign : bv_bit pc 0 = false)
    by (apply halfword_pc_bit0; exact Hmod0).
  apply (base_alu_bare_quiescent_macro cfg irqs mtime h s base size ram
    step_no exit_wait c rd Hinit Hirq Hempty Hwait Hint).
  - exact Hnc.
  - exact Hvm.
  - exact Hsail.
  - exact Halign.
  - exact Hbare.
  - exact Hp0.
  - exact Hp1.
  - exact Hrlo0.
  - exact Hrhi0.
  - exact Hfetch.
Qed.

(* ------------------------------------------------------------------ *)
(* ADDI instance.  The decoder is checked to be the expected        *)
(* I_OpImm/ITYPE before handing the word to the generic wrapper.       *)
(* ------------------------------------------------------------------ *)

Corollary addi_bare_quiescent_macro_halfword `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (imm : bv 12) (rs rd : reg_id) r rhi :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  sail_misa_c_enabled s ->
  let pc := hart_pc h in
  ram_word32 ram pc = encode_opimm ST.ADDI imm rs rd ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) (bv_add_Z pc 2) ->
  sail_bare_halfword_fetch_profile base size s pc r rhi ->
  exists ic s' tr,
    let h' := retire_base_alu h (BaseImm ST.ADDI imm rs) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hwait Hint Hcm pc Hword Hbare Hp0 Hp1 Hprofile.
  assert (Hnc : is_compressed (ram_half ram pc) = false)
    by (apply (ram_opimm_not_compressed ram pc ST.ADDI imm rs rd Hword)).
  assert (Hvm : decode32 (ram_word32 ram pc) =
      Some (vm_base_alu (BaseImm ST.ADDI imm rs) rd)).
  { rewrite Hword. cbn [vm_base_alu]. apply vm_decode_opimm. }
  assert (Hsail : Sail.ext_decode (ram_word32 ram pc) =
      ST.returnM (sail_base_alu (BaseImm ST.ADDI imm rs) rd)).
  { rewrite Hword. cbn [sail_base_alu]. apply sail_decode_opimm. }
  apply (base_alu_bare_quiescent_macro_halfword cfg irqs mtime h s
    base size ram step_no exit_wait (BaseImm ST.ADDI imm rs) rd r rhi
    Hinit Hirq Hempty Hwait Hint Hcm Hnc Hvm Hsail Hbare Hp0 Hp1 Hprofile).
Qed.
