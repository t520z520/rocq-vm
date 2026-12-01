From Stdlib Require Import List.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge PCBridge
  DecodedBaseALU DecodeEquiv_OpImm SeqMacro ClockBridge.
From RocqVM.Base Require Import BitOps.

(* A common instruction word is enough for this fragment: the Sail suffix
   explicitly calls ext_decode rather than taking an instruction AST as input.
   The caller still supplies the fetch and prepares Sail's fall-through PC. *)
Theorem opimm_word_hart_and_sail `{FloatOps} cfg irqs mtime fallback h s
    (op : ST.iop) (imm : bv 12) (rs rd : reg_id) txns len tlb ic base size ram :
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let word := encode_opimm op imm rs rd in
  fetch_instr cfg h txns (FetchOk len word (decode32 word) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  let h' := retire_base_alu h (BaseImm op imm rs) rd tlb ic len in
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.ext_decode word) (fun ins =>
        ST.Defs.bind (Sail.execute ins) (fun _ => Sail.tick_pc tt)))
      s tt s' tr /\
    R_pc h' s' /\ R_xregs h' s'.
Proof.
  intros HR Hnext Hempty Hw Hi word Hfetch Hbus h'.
  unfold word in *. rewrite vm_decode_opimm in Hfetch.
  rewrite sail_decode_opimm.
  exact (decoded_base_alu_hart_and_sail cfg irqs mtime fallback h s
    (BaseImm op imm rs) rd txns len (encode_opimm op imm rs rd) tlb ic
    base size ram HR Hnext Hempty Hw Hi Hfetch Hbus).
Qed.

(* This composition includes counter accounting, but is still a factored
   suffix: the prelude must establish the prepared PC and retirement latch. *)
Theorem opimm_word_counter_suffix `{FloatOps} cfg irqs mtime fallback h s
    (op : ST.iop) (imm : bv 12) (rs rd : reg_id) txns len tlb ic base size ram :
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let word := encode_opimm op imm rs rd in
  fetch_instr cfg h txns (FetchOk len word (decode32 word) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  let s_body := base_alu_pc_state h s (BaseImm op imm rs) rd in
  R_counters (hart_csr h) s_body ->
  clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0) ->
  ST.register_lookup sail_minstret_increment_reg s_body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2) ->
  let h' := retire_base_alu h (BaseImm op imm rs) rd tlb ic len in
  exists tr,
    let s' := counter_suffix_state true s_body in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_run (with_registers fallback)
      (ST.Defs.bind
        (ST.Defs.bind (Sail.ext_decode word) (fun ins =>
          ST.Defs.bind (Sail.execute ins) (fun _ => Sail.tick_pc tt)))
        (fun _ => ST.Defs.bind (sail_retire_counter true) (fun _ => Sail.tick_clock tt)))
      s tt s' tr /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s'.
Proof.
  intros HR Hnext Hempty Hw Hi word Hfetch Hbus s_body Hc Hcy Hir h'.
  unfold word in *. rewrite vm_decode_opimm in Hfetch.
  destruct (decoded_base_alu_hart_and_sail_exact cfg irqs mtime fallback h s
    (BaseImm op imm rs) rd txns len (encode_opimm op imm rs rd) tlb ic
    base size ram HR Hnext Hempty Hw Hi Hfetch Hbus) as (tb & Hmacro & Hrun & Hpc & Hx).
  fold s_body in Hrun, Hpc, Hx. fold h' in Hmacro, Hpc, Hx.
  destruct (sail_retire_counter_exact fallback true s_body) as [ti Hri].
  destruct (sail_tick_clock_exact fallback (retire_counter_state true s_body)) as [tc Htick].
  exists (tb ++ (ti ++ tc))%list. cbv zeta.
  split; [exact Hmacro |]. split.
  - rewrite sail_decode_opimm. eapply sail_run_bind; [exact Hrun |].
    eapply sail_run_bind; eassumption.
  - split; [unfold R_pc; now rewrite counter_suffix_preserves_pc |].
    split; [intro r; now rewrite counter_suffix_preserves_xread |].
    assert (Hcsr : hart_csr h' = bump_counters true (hart_csr h)).
    { unfold h', retire_base_alu, retire_to, write_xreg.
      destruct (decidable.bool_decide _); reflexivity. }
    rewrite Hcsr. destruct Hc as [Hcycle Hinst].
    unfold counter_suffix_state, R_counters, bump_counters, bump_counters_with.
    split; cbn [set_counters].
    + rewrite tick_clock_mcycle, retire_counter_preserves_clock_gate,
        retire_counter_lookup_other, Hcy, Hcycle by reflexivity. reflexivity.
    + rewrite tick_clock_preserves_minstret, retire_counter_minstret, Hir, Hinst. reflexivity.
Qed.
