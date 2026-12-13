(** Full [R_hart] preservation for a quiescent Bare base-ALU macro-step,
    with a decoder-complete ITYPE corollary. *)
From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart CSR FloatOps PMP Sv39 Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SeqMacro
  DecodedBaseALU DecodeEquiv_OpImm RamReadAdapter BareFetch ClockBridge ActiveOpImm
  HartStateEquiv StepEquiv StepEquiv_AluState StepEquiv_RHartPres Bitfield OpImmComposition.

Open Scope Z_scope.

Theorem base_alu_bare_step_R_hart `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait c rd r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := ram_word32 ram pc in
  is_compressed (ram_half ram pc) = false ->
  decode32 word = Some (vm_base_alu c rd) ->
  Sail.ext_decode word = ST.returnM (sail_base_alu c rd) ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_base_alu h c rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_hart h' s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hbare Hsel pc hi word Hnc Hdecode Hsdecode Halign Hbaref Hperm0 Hperm1 Hrange4 Hrange0 Hrange1 Hprof.
  pose proof (R_bare_boundary_hart h s Hbare) as Hh.
  pose proof (R_bare_boundary_wait h s Hbare) as Hwait.
  pose proof (R_bare_boundary_irqs_quiescent h s Hbare) as Hirq.
  assert (Hlow : bv_extract 0 2 word = Z_to_bv 2 3).
  { unfold is_compressed in Hnc.
    rewrite Bool.negb_false_iff, bool_decide_eq_true in Hnc.
    unfold word, ram_word32. rewrite (extract_concat_low 16 16) by lia.
    apply bv_eq. exact Hnc. }
  destruct (bare_alu_sail_final_runs base size h s ram step_no exit_wait c rd r
    (R_hart_pc h s Hh) (R_hart_xregs h s Hh)
    (R_hart_active h s Hh Hwait)
    (R_hart_no_trigger_index h s Hh) (R_hart_no_landing_pad h s Hh)
    Hirq Hsdecode Hlow Halign Hrange4 Hprof) as [tcanonical Hcanonical].
  destruct (base_alu_bare_quiescent_macro_full cfg irqs mtime h s base size ram step_no exit_wait c rd r
    (R_bare_boundary_opimm_initial h s Hbare) Hirq (R_hart_sbuf_nil h s Hh) Hwait Hsel
    Hnc Hdecode Hsdecode Halign Hbaref Hperm0 Hperm1 Hrange4 Hrange0 Hrange1 Hprof)
    as (ic & s' & tr & Hhart & Hsail & Hram & Hp & Hx & Hc & Htime).
  pose proof (bare_alu_sail_final_unique base size h s ram step_no exit_wait
    c rd s' tcanonical tr Hcanonical Hsail) as Hcanonical_state.
  subst s'.
  exists ic, (bare_alu_sail_final h s c rd), tr.
  exact (conj Hhart (conj Hsail (conj Hram (conj
    (R_hart_bare_alu_retire h s c rd (hart_tlb h) ic 4 Hh Hp Hx Hc) Htime)))).
Qed.

Corollary opimm_bare_step_R_hart `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait op imm rs rd r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_opimm op imm rs rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_base_alu h (BaseImm op imm rs) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_hart h' s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hbare Hsel pc hi word Hword Halign Hbaref Hperm0 Hperm1 Hrange4 Hrange0 Hrange1 Hprof.
  apply (base_alu_bare_step_R_hart cfg irqs mtime h s base size ram step_no exit_wait
    (BaseImm op imm rs) rd r Hbare Hsel); try assumption.
  - exact (ram_opimm_not_compressed ram pc op imm rs rd Hword).
  - unfold pc in Hword. rewrite Hword. apply vm_decode_opimm.
  - unfold pc in Hword. rewrite Hword. apply sail_decode_opimm.
Qed.
