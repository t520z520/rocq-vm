From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps PMP Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SeqMacro ClockBridge
  PCBridge XRegBridge BareFetch Bitfield RamReadAdapter DecodedBaseALU DecodeEquiv_Op ActiveOpImm.

Open Scope Z_scope.

Lemma encode_op_low_two op rs1 rs2 rd :
  bv_extract 0 2 (encode_op op rs1 rs2 rd) = Z_to_bv 2 3.
Proof.
  unfold encode_op.
  rewrite (extract_concat_low 7 25), (extract_concat_low 5 20),
    (extract_concat_low 5 15), (extract_concat_low 3 12), (extract_concat_low 5 7) by lia.
  apply bv_eq. reflexivity.
Qed.

(* Register-register base ALU, using the same actual macro proof as ITYPE.
   The fetch premise remains explicit on the Sail side. *)
Corollary op_bare_quiescent_macro `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait op rs1 rs2 rd :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_op op rs1 rs2 rd in
  ram_word32 ram pc = word ->
  bv_bit pc 0 = false ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  (exists tf, let s0 := sample_retirement_state (quiescent_irq_state s) in
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s0, ram) (ST.F_Base word) (s0, ram) tf) ->
  exists ic s' tr,
    let h' := retire_base_alu h (BaseReg op rs1 rs2) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hw Hint pc hi word Hword Halign Hbare Hp0 Hp1 Hr0 Hr1 Hfetch.
  unfold pc in Hword.
  apply (base_alu_bare_quiescent_macro cfg irqs mtime h s base size ram step_no exit_wait
    (BaseReg op rs1 rs2) rd Hinit Hirq Hempty Hw Hint).
  - apply ram_word32_not_compressed. rewrite Hword. apply encode_op_low_two.
  - rewrite Hword. apply vm_decode_op.
  - rewrite Hword. apply sail_decode_op.
  - exact Halign.
  - exact Hbare.
  - exact Hp0.
  - exact Hp1.
  - exact Hr0.
  - exact Hr1.
  - now rewrite Hword.
Qed.

Corollary op_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait op rs1 rs2 rd r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_op op rs1 rs2 rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_base_alu h (BaseReg op rs1 rs2) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hw Hint pc hi word Hword Hrem Hbare Hp0 Hp1 Hr4 Hr2 Hhi Hprof.
  unfold pc in Hword.
  apply (base_alu_bare_quiescent_macro_full cfg irqs mtime h s base size ram step_no exit_wait
    (BaseReg op rs1 rs2) rd r Hinit Hirq Hempty Hw Hint).
  - apply ram_word32_not_compressed. rewrite Hword. apply encode_op_low_two.
  - rewrite Hword. apply vm_decode_op.
  - rewrite Hword. apply sail_decode_op.
  - exact Hrem.
  - exact Hbare.
  - exact Hp0.
  - exact Hp1.
  - exact Hr4.
  - exact Hr2.
  - exact Hhi.
  - exact Hprof.
Qed.
