From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps PMP Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailRunDeterminism SeqMacro StoreBuffer BareFetch BareMemMacro RamChunks
  XRegBridge PCBridge ClockBridge RamReadAdapter RamWriteAdapter SailIrqUpdate ActiveOpImm
  MemComposition MemFetchComposition.

Import ListNotations.
Open Scope Z_scope.

(* A constructed match suffices for the Sail-to-Hart direction once the
   handler and clock policy are fixed: every successful Sail run agrees
   with the witness, and the Hart macro expands to actual paired steps. *)
Theorem realize_sail_macro_outcome `{FloatOps} {B}
    cfg irqs mtime (bus : BusSlaveRel B)
    (handle : effect_handler_on (ST.regstate * B)) step_no exit_wait tick
    h s b (observe : HartState -> bool -> ST.regstate -> B -> list SailEvent -> Prop) :
  (exists ts h' waiting s' b' tr,
    hart_seq_macro_step cfg irqs mtime bus h b ts h' b' /\
    sail_macro_step handle step_no exit_wait tick s b waiting s' b' tr /\
    observe h' waiting s' b' tr) ->
  forall waiting s' b' tr,
    sail_macro_step handle step_no exit_wait tick s b waiting s' b' tr ->
    exists ts h',
      paired_steps cfg irqs mtime bus h b ts h' b' /\
      hart_sbuf h' = [] /\ observe h' waiting s' b' tr.
Proof.
  intros (ts & h' & w0 & s0 & b0 & tr0 & Hhart & Hsail & Hobs)
    waiting s' b' tr Hrun.
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsail Hrun)
    as (-> & -> & -> & ->).
  destruct (hart_seq_macro_step_sound _ _ _ _ _ _ _ _ _ Hhart)
    as [Hsteps Hempty].
  exists ts, h'. now repeat split.
Qed.

Theorem bare_ram_load_realizes_sail `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait w signed imm rs rd r :
  (w = W8 -> signed = true) ->
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  ram_word32 ram pc = encode_load w signed imm rs rd ->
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
  forall waiting s' ram' tr,
    sail_macro_step (registers_and_ram_reads base size)
      step_no exit_wait (fun _ => true) s ram waiting s' ram' tr ->
    exists h',
      paired_steps cfg irqs mtime (ram_bus_step base size) h ram
        (fetch32_txns ram pc ++ [ram_read_txn ram RData (va, w)]) h' ram' /\
      hart_sbuf h' = [] /\ waiting = false /\ ram' = ram /\
      bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram' /\
      R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
      ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hw Hrel Hirq Hempty Hwait Hint pc hi Hword Hrem Hbaref Hplo Hphi
    Hr4 Hr2 Hhi va HbareL HpermL HrangeL HboundL HremL HmemL Hprof waiting s' ram' tr Hrun.
  destruct (load_bare_quiescent_macro_full cfg irqs mtime h s
    base size ram step_no exit_wait w signed imm rs rd r Hw Hrel Hirq Hempty Hwait Hint
    Hword Hrem Hbaref Hplo Hphi Hr4 Hr2 Hhi HbareL HpermL HrangeL HboundL HremL HmemL Hprof)
    as (ic & s0 & tr0 & Hhart & Hsail & Hbus & Hpc & Hx & Hc & Htime).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hsail)
    as (-> & -> & -> & ->).
  destruct (hart_seq_macro_step_sound _ _ _ _ _ _ _ _ _ Hhart) as [Hsteps Hsbuf].
  eexists. exact (conj Hsteps (conj Hsbuf (conj eq_refl (conj eq_refl
    (conj Hbus (conj Hpc (conj Hx (conj Hc Htime)))))))).
Qed.

(* Local SC-to-relaxed inclusion for the aligned Bare store profile,
   not a claim about arbitrary Sail handlers or concurrent intermediate RAM. *)
Theorem bare_ram_store_realizes_sail `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait w imm rs1 rs2 r :
  (base + size < bv_modulus 64)%Z ->
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  ram_word32 ram pc = encode_store w imm rs1 rs2 ->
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
  forall waiting s' ram' tr,
    sail_macro_step (registers_and_ram base size)
      step_no exit_wait (fun _ => true) s ram waiting s' ram' tr ->
    exists h',
      let bytes := word_to_le_bytes w (read_xreg h rs2) in
      let buffer := sbuf_enqueue_bytes_aux va bytes in
      paired_steps cfg irqs mtime (ram_bus_step base size) h ram
        (fetch32_txns ram pc ++ map drain_txn buffer) h' ram' /\
      hart_sbuf h' = [] /\ waiting = false /\
      ram' = mem_write_bytes ram va bytes /\
      bus_txns_step (ram_bus_step base size)
        (flat_map write_drain_txns (ram_writes base size tr)) ram ram' /\
      R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
      ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hlimit Hrel Hirq Hempty Hwait Hint pc hi Hword Hrem Hbaref Hplo Hphi
    Hr4 Hr2 Hhi va HbareS HpermS HrangeS HboundS HremS HmemS Hprof waiting s' ram' tr Hrun.
  destruct (store_bare_quiescent_macro_full cfg irqs mtime h s
    base size ram step_no exit_wait w imm rs1 rs2 r Hlimit Hrel Hirq Hempty Hwait Hint
    Hword Hrem Hbaref Hplo Hphi Hr4 Hr2 Hhi HbareS HpermS HrangeS HboundS HremS HmemS Hprof)
    as (ic & s0 & tr0 & Hhart & Hsail & Hbus & Hpc & Hx & Hc & Htime).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hsail)
    as (-> & -> & -> & ->).
  destruct (hart_seq_macro_step_sound _ _ _ _ _ _ _ _ _ Hhart) as [Hsteps Hsbuf].
  eexists. exact (conj Hsteps (conj Hsbuf (conj eq_refl (conj eq_refl
    (conj Hbus (conj Hpc (conj Hx (conj Hc Htime)))))))).
Qed.
