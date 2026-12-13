(** Full [R_hart] preservation for quiescent Bare base-ALU macro-steps of the
    remaining decoder families: register-register (RV64I and RV64W),
    immediate shifts (RV64I and RV64W), and [ADDIW].

    Each corollary is the decoder-discharge layer on top of the compiled
    [base_alu_bare_step_R_hart] macro from [StepEquiv_OpImmRHart.v].  The
    low-two-bit, RocqVM decode, and Sail decode facts are taken from the
    existing [RegALUComposition], [RegALUWComposition], and
    [ShiftImmComposition] developments, exactly as in the ITYPE corollary. *)

From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart CSR FloatOps PMP Sv39 Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SeqMacro
  DecodedBaseALU RamReadAdapter BareFetch ActiveOpImm ClockBridge
  HartStateEquiv StepEquiv StepEquiv_AluState StepEquiv_RHartPres Bitfield
  DecodeEquiv_Op DecodeEquiv_OpW DecodeEquiv_ShiftImm
  RegALUComposition RegALUWComposition ShiftImmComposition
  StepEquiv_OpImmRHart.

Open Scope Z_scope.

Corollary op_bare_step_R_hart `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait op rs1 rs2 rd r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_op op rs1 rs2 rd in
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
    let h' := retire_base_alu h (BaseReg op rs1 rs2) rd (hart_tlb h) ic 4 in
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
  unfold pc in Hword.
  apply (base_alu_bare_step_R_hart cfg irqs mtime h s base size ram step_no exit_wait
    (BaseReg op rs1 rs2) rd r Hbare Hsel); try assumption.
  - apply ram_word32_not_compressed. rewrite Hword. apply encode_op_low_two.
  - rewrite Hword. cbn [vm_base_alu]. apply vm_decode_op.
  - rewrite Hword. cbn [sail_base_alu]. apply sail_decode_op.
Qed.

Corollary opw_bare_step_R_hart `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait op rs1 rs2 rd r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_opw op rs1 rs2 rd in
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
    let h' := retire_base_alu h (BaseRegW op rs1 rs2) rd (hart_tlb h) ic 4 in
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
  unfold pc in Hword.
  apply (base_alu_bare_step_R_hart cfg irqs mtime h s base size ram step_no exit_wait
    (BaseRegW op rs1 rs2) rd r Hbare Hsel); try assumption.
  - apply ram_word32_not_compressed. rewrite Hword. apply encode_opw_low_two.
  - rewrite Hword. cbn [vm_base_alu]. apply vm_decode_opw.
  - rewrite Hword. cbn [sail_base_alu]. apply sail_decode_opw.
Qed.

Corollary shiftimm_bare_step_R_hart `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait op shamt rs rd r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_shiftimm op shamt rs rd in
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
    let h' := retire_base_alu h (BaseShift op shamt rs) rd (hart_tlb h) ic 4 in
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
  unfold pc in Hword.
  apply (base_alu_bare_step_R_hart cfg irqs mtime h s base size ram step_no exit_wait
    (BaseShift op shamt rs) rd r Hbare Hsel); try assumption.
  - apply ram_word32_not_compressed. rewrite Hword. apply encode_shiftimm_low_two.
  - rewrite Hword. cbn [vm_base_alu]. apply vm_decode_shiftimm.
  - rewrite Hword. cbn [sail_base_alu]. apply sail_decode_shiftimm.
Qed.

Corollary shiftimm32_bare_step_R_hart `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait op shamt rs rd r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_shiftimm32 op shamt rs rd in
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
    let h' := retire_base_alu h (BaseShiftW op shamt rs) rd (hart_tlb h) ic 4 in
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
  unfold pc in Hword.
  apply (base_alu_bare_step_R_hart cfg irqs mtime h s base size ram step_no exit_wait
    (BaseShiftW op shamt rs) rd r Hbare Hsel); try assumption.
  - apply ram_word32_not_compressed. rewrite Hword. apply encode_shiftimm32_low_two.
  - rewrite Hword. cbn [vm_base_alu]. apply vm_decode_shiftimm32.
  - rewrite Hword. cbn [sail_base_alu]. apply sail_decode_shiftimm32.
Qed.

Corollary addiw_bare_step_R_hart `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait imm rs rd r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_addiw imm rs rd in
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
    let h' := retire_base_alu h (BaseAddIW imm rs) rd (hart_tlb h) ic 4 in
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
  unfold pc in Hword.
  apply (base_alu_bare_step_R_hart cfg irqs mtime h s base size ram step_no exit_wait
    (BaseAddIW imm rs) rd r Hbare Hsel); try assumption.
  - apply ram_word32_not_compressed. rewrite Hword. apply encode_addiw_low_two.
  - rewrite Hword. cbn [vm_base_alu]. apply vm_decode_addiw.
  - rewrite Hword. cbn [sail_base_alu]. apply sail_decode_addiw.
Qed.
