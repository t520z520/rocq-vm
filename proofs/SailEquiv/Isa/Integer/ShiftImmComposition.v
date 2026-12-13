From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps PMP Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SeqMacro ClockBridge
  PCBridge XRegBridge BareFetch Bitfield RamReadAdapter DecodedBaseALU ActiveOpImm DecodeEquiv_ShiftImm.

Open Scope Z_scope.

Local Ltac low_concat n m := rewrite (extract_concat_low n m) by lia.

Lemma encode_shiftimm_low_two op shamt rs rd :
  bv_extract 0 2 (encode_shiftimm op shamt rs rd) = Z_to_bv 2 3.
Proof.
  unfold encode_shiftimm.
  low_concat 6%N 26%N. low_concat 6%N 20%N. low_concat 5%N 15%N.
  low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply bv_eq. reflexivity.
Qed.

Lemma encode_shiftimm32_low_two op shamt rs rd :
  bv_extract 0 2 (encode_shiftimm32 op shamt rs rd) = Z_to_bv 2 3.
Proof.
  unfold encode_shiftimm32.
  low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N.
  low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply bv_eq. reflexivity.
Qed.

Lemma encode_addiw_low_two imm rs rd :
  bv_extract 0 2 (encode_addiw imm rs rd) = Z_to_bv 2 3.
Proof.
  unfold encode_addiw.
  low_concat 12%N 20%N. low_concat 5%N 15%N. low_concat 3%N 12%N.
  low_concat 5%N 7%N.
  apply bv_eq. reflexivity.
Qed.

Corollary shiftimm_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait op shamt rs rd r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_shiftimm op shamt rs rd in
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
    let h' := retire_base_alu h (BaseShift op shamt rs) rd (hart_tlb h) ic 4 in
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
    (BaseShift op shamt rs) rd r Hinit Hirq Hempty Hw Hint).
  - apply ram_word32_not_compressed. rewrite Hword. apply encode_shiftimm_low_two.
  - rewrite Hword. cbn [vm_base_alu]. apply vm_decode_shiftimm.
  - rewrite Hword. cbn [sail_base_alu]. apply sail_decode_shiftimm.
  - exact Hrem.
  - exact Hbare.
  - exact Hp0.
  - exact Hp1.
  - exact Hr4.
  - exact Hr2.
  - exact Hhi.
  - exact Hprof.
Qed.

Corollary shiftimm32_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait op shamt rs rd r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_shiftimm32 op shamt rs rd in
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
    let h' := retire_base_alu h (BaseShiftW op shamt rs) rd (hart_tlb h) ic 4 in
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
    (BaseShiftW op shamt rs) rd r Hinit Hirq Hempty Hw Hint).
  - apply ram_word32_not_compressed. rewrite Hword. apply encode_shiftimm32_low_two.
  - rewrite Hword. cbn [vm_base_alu]. apply vm_decode_shiftimm32.
  - rewrite Hword. cbn [sail_base_alu]. apply sail_decode_shiftimm32.
  - exact Hrem.
  - exact Hbare.
  - exact Hp0.
  - exact Hp1.
  - exact Hr4.
  - exact Hr2.
  - exact Hhi.
  - exact Hprof.
Qed.

Corollary addiw_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait imm rs rd r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_addiw imm rs rd in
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
    let h' := retire_base_alu h (BaseAddIW imm rs) rd (hart_tlb h) ic 4 in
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
    (BaseAddIW imm rs) rd r Hinit Hirq Hempty Hw Hint).
  - apply ram_word32_not_compressed. rewrite Hword. apply encode_addiw_low_two.
  - rewrite Hword. cbn [vm_base_alu]. apply vm_decode_addiw.
  - rewrite Hword. cbn [sail_base_alu]. apply sail_decode_addiw.
  - exact Hrem.
  - exact Hbare.
  - exact Hp0.
  - exact Hp1.
  - exact Hr4.
  - exact Hr2.
  - exact Hhi.
  - exact Hprof.
Qed.
