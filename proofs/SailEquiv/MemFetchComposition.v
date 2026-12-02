From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn SailMacro
  SeqMacro StoreBuffer RamDrain RamChunks BareFetch BareMemMacro RamReadAdapter
  RamWriteAdapter XRegBridge PCBridge ClockBridge Bitfield SailWordOps SailByteAssembly
  SailPlainRamRead SailBareTranslate SailCheckedRamRead TryStepSuccess ActiveOpImm
  FetchWordAgreement MemComposition.
From RocqVMProofs.SailEquiv Require SailPostlude SailIrqUpdate.

Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Small local helpers shared by the load and store corollaries.       *)
(* ------------------------------------------------------------------ *)

Local Lemma aligned4_bit0 (pc : word64) :
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_bit pc 0 = false.
Proof.
  intro Hrem.
  assert (Hmod : bv_unsigned pc mod 4 = 0).
  { rewrite Z.rem_mod_nonneg in Hrem by (pose proof (bv_unsigned_in_range 64 pc); lia). exact Hrem. }
  unfold bv_bit. cbn [Z.of_N].
  rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 2 0) by lia.
  change (2 ^ 2) with 4. rewrite Hmod. reflexivity.
Qed.

Local Lemma not_compressed_low2 ram pc :
  is_compressed (ram_half ram pc) = false ->
  bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3.
Proof.
  intro Hnc. unfold is_compressed in Hnc.
  rewrite Bool.negb_false_iff, bool_decide_eq_true in Hnc.
  unfold ram_word32. rewrite (extract_concat_low 16 16) by lia.
  apply bv_eq. exact Hnc.
Qed.

Local Lemma bare_fetch_profile_preserved s pc r :
  sail_bare_fetch_profile s pc r ->
  sail_bare_fetch_profile (sample_retirement_state (quiescent_irq_state s)) pc r.
Proof.
  intros [Hpriv Hclint Hsig Hhtif Hmatch Hexec Hpmp].
  constructor;
    unfold quiescent_irq_state;
    rewrite ?sample_retirement_lookup_other, ?SailIrqUpdate.update_mip_state_lookup_other by reflexivity;
    assumption.
Qed.

(* The framed fetch premise shared by both memory macro corollaries. *)
Local Lemma framed_fetch_of_bare_profile base size h s ram word r :
  R_opimm_initial h s ->
  let pc := hart_pc h in
  ram_word32 ram pc = word ->
  range_contains base size pc W4 = true ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  is_compressed (ram_half ram pc) = false ->
  sail_bare_fetch_profile s pc r ->
  exists tf,
    let s0 := sample_retirement_state (quiescent_irq_state s) in
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s0, ram) (ST.F_Base word) (s0, ram) tf.
Proof.
  intros Hinit pc Hword Hrange Hrem Hnc Hprof.
  pose proof (bare_fetch_profile_preserved s pc r Hprof)
    as [Hpriv Hclint Hsig Hhtif Hmatch Hexec Hpmp].
  set (s0 := sample_retirement_state (quiescent_irq_state s)).
  assert (Hpc0 : sail_pc s0 = pc).
  { destruct Hinit as [Hpc _]. unfold R_pc in Hpc.
    unfold s0, quiescent_irq_state, sail_pc.
    rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
    symmetry. exact Hpc. }
  assert (Hfetch : exists tf,
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s0, ram) (ST.F_Base (ram_word32 ram pc)) (s0, ram) tf).
  { pose proof (sail_fetch_base_bare_machine base size s0 ram r) as Hfb.
    rewrite Hpc0 in Hfb.
    apply Hfb; try assumption.
    apply (not_compressed_low2 ram pc Hnc). }
  destruct Hfetch as [tf Htf]. exists tf. now rewrite Hword in Htf.
Qed.

(* ------------------------------------------------------------------ *)
(* Aligned load and store macros with the fetch premise discharged.    *)
(* ------------------------------------------------------------------ *)

Corollary load_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait w signed imm rs rd r :
  (w = W8 -> signed = true) ->
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_load w signed imm rs rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccLoad) = false ->
  ram_permission cfg (hart_csr h) (hart_priv h) AccLoad (va, w) ->
  range_contains base size va w = true ->
  (bv_unsigned va + width_bytes_Z w < bv_modulus 64)%Z ->
  Z.rem (bv_unsigned va) (width_bytes_Z w) = 0 ->
  sail_bare_machine_mem_ok s va w false ->
  sail_bare_fetch_profile s pc r ->
  let bytes := mem_read_bytes ram va (width_bytes w) in
  let v := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
  exists ic s' tr,
    let h' := retire_to (write_xreg (set_icache (set_tlb h (hart_tlb h)) ic) rd v)
      (bv_add_Z pc 4) in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc ++ [ram_read_txn ram RData (va, w)]) h' ram /\
    sail_macro_step (registers_and_ram_reads base size)
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hw Hrel Hirq Hempty Hwait Hint pc hi word Hword Hrem Hbaref Hplo Hphi
    Hr4 Hr2 Hhi va HbareL HpermL HrangeL HboundL HremL HmemL Hprof.
  assert (Hnc : is_compressed (ram_half ram pc) = false).
  { apply (ram_load_not_compressed ram pc w signed imm rs rd). exact Hword. }
  pose proof (framed_fetch_of_bare_profile base size h s ram word r
    Hrel Hword Hr4 Hrem Hnc Hprof) as Hfetch.
  apply (load_bare_quiescent_macro cfg irqs mtime h s base size ram step_no exit_wait
    w signed imm rs rd Hw Hrel Hirq Hempty Hwait Hint).
  - exact Hword.
  - exact (aligned4_bit0 pc Hrem).
  - exact Hbaref.
  - exact Hplo.
  - exact Hphi.
  - exact Hr2.
  - exact Hhi.
  - exact HbareL.
  - exact HpermL.
  - exact HrangeL.
  - exact HboundL.
  - exact HremL.
  - exact HmemL.
  - exact Hfetch.
Qed.

Corollary store_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait w imm rs1 rs2 r :
  (base + size < bv_modulus 64)%Z ->
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_store w imm rs1 rs2 in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccStore) = false ->
  ram_permission cfg (hart_csr h) (hart_priv h) AccStore (va, w) ->
  range_contains base size va w = true ->
  (bv_unsigned va + width_bytes_Z w < bv_modulus 64)%Z ->
  Z.rem (bv_unsigned va) (width_bytes_Z w) = 0 ->
  sail_bare_machine_mem_ok s va w true ->
  sail_bare_fetch_profile s pc r ->
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let buffer := sbuf_enqueue_bytes_aux va bytes in
  let ram' := mem_write_bytes ram va bytes in
  exists ic s' tr,
    let h' := set_sbuf (retire_to (set_sbuf (set_icache (set_tlb h (hart_tlb h)) ic) buffer)
      (bv_add_Z pc 4)) [] in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc ++ map drain_txn buffer) h' ram' /\
    sail_macro_step (registers_and_ram base size)
      step_no exit_wait (fun _ => true) s ram false s' ram' tr /\
    bus_txns_step (ram_bus_step base size) (flat_map write_drain_txns (ram_writes base size tr)) ram ram' /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hlimit Hrel Hirq Hempty Hwait Hint pc hi word Hword Hrem Hbaref Hplo Hphi
    Hr4 Hr2 Hhi va HbareS HpermS HrangeS HboundS HremS HmemS Hprof.
  assert (Hnc : is_compressed (ram_half ram pc) = false).
  { apply (ram_store_not_compressed ram pc w imm rs1 rs2). exact Hword. }
  pose proof (framed_fetch_of_bare_profile base size h s ram word r
    Hrel Hword Hr4 Hrem Hnc Hprof) as Hfetch.
  apply (store_bare_quiescent_macro cfg irqs mtime h s base size ram step_no exit_wait
    w imm rs1 rs2 Hlimit Hrel Hirq Hempty Hwait Hint).
  - exact Hword.
  - exact (aligned4_bit0 pc Hrem).
  - exact Hbaref.
  - exact Hplo.
  - exact Hphi.
  - exact Hr2.
  - exact Hhi.
  - exact HbareS.
  - exact HpermS.
  - exact HrangeS.
  - exact HboundS.
  - exact HremS.
  - exact HmemS.
  - exact Hfetch.
Qed.
