From Stdlib Require Import List ZArith.
From stdpp Require Import base decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacro StoreBuffer RamDrain RamChunks.

Import ListNotations.

(* No Sail hypothesis here: these are reusable witnesses in the relational
   Hart model, using a common legal instruction fetch as a premise. *)
Section BareMem.
  Context `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64).
  Context (base size : Z).

  Theorem bare_integer_load_macro h ram fetch len raw tlb ic w signed rd rs imm :
    hart_sbuf h = [] ->
    hart_wait h = false ->
    select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
    fetch_instr cfg h fetch (FetchOk len raw (Some (I_Load w signed rd rs imm)) tlb ic) ->
    bus_txns_step (ram_bus_step base size) fetch ram ram ->
    let cs := hart_csr h in
    let priv := hart_priv h in
    let va := bv_add (read_xreg h rs) imm in
    let chunks := split_access_chunks va w in
    translation_active cs (effective_priv cs priv AccLoad) = false ->
    (cfg_sail_scalar_access cfg && negb (is_aligned va w))%bool = false ->
    Forall (ram_permission cfg cs priv AccLoad) chunks ->
    Forall (fun '(addr, width) => range_contains base size addr width = true) chunks ->
    let reads := map (ram_read_txn ram RData) chunks in
    let bytes := mem_read_bytes ram va (width_bytes w) in
    let v := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
    let h' := retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd v)
      (bv_add_Z (hart_pc h) len) in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram (fetch ++ reads) h' ram.
  Proof.
    intros Hempty Hwait Hirq Hfetch Hfetchbus cs priv va chunks Hbare Hlegacy Hperm Hrange reads bytes v h'.
    destruct (load_ram_split cfg cs priv tlb va w base size ram Hbare Hperm Hrange)
      as [Hload Hreadbus].
    assert (Hstep : hart_step cfg irqs mtime h (HBus (fetch ++ reads)) h').
    { eapply Step_Load; [exact Hwait | exact Hirq | exact Hfetch |].
      unfold load_scalar_using. fold cs priv va. now rewrite Hlegacy, Hempty. }
    assert (Hbuf : hart_sbuf h' = []).
    { unfold h'. unfold write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); exact Hempty. }
    replace h' with (set_sbuf h' []) at 1.
    2: { destruct h'; cbn in Hbuf; now subst. }
    replace (fetch ++ reads) with
      (hart_event_txns (HBus (fetch ++ reads)) ++ map drain_txn (hart_sbuf h'))
      by now rewrite Hbuf, app_nil_r.
    eapply SeqMacro with (b1 := ram).
    - exact Hempty.
    - now constructor.
    - eapply bus_txns_step_append; eassumption.
    - rewrite Hbuf. constructor.
  Qed.

  Theorem bare_integer_store_macro h ram fetch len raw tlb ic w rs1 rs2 imm :
    hart_sbuf h = [] ->
    hart_wait h = false ->
    select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
    fetch_instr cfg h fetch (FetchOk len raw (Some (I_Store w rs1 rs2 imm)) tlb ic) ->
    bus_txns_step (ram_bus_step base size) fetch ram ram ->
    let cs := hart_csr h in
    let priv := hart_priv h in
    let va := bv_add (read_xreg h rs1) imm in
    translation_active cs (effective_priv cs priv AccStore) = false ->
    (cfg_sail_scalar_access cfg && negb (is_aligned va w))%bool = false ->
    Forall (ram_permission cfg cs priv AccStore) (split_access_chunks va w) ->
    range_contains base size va w = true ->
    (bv_unsigned va + width_bytes_Z w < bv_modulus 64)%Z ->
    let data := read_xreg h rs2 in
    let bytes := word_to_le_bytes w data in
    let buffer := sbuf_enqueue_bytes_aux va bytes in
    let h' := retire_to (set_sbuf (set_icache (set_tlb h tlb) ic) buffer)
      (bv_add_Z (hart_pc h) len) in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch ++ map drain_txn buffer) (set_sbuf h' []) (mem_write_bytes ram va bytes).
  Proof.
    intros Hempty Hwait Hirq Hfetch Hfetchbus cs priv va Hbare Hlegacy Hperm Hrange Hbound data bytes buf h'.
    assert (Hstore : store_chunks cfg cs priv [] tlb (split_access_chunks va w) bytes []
      (StoreOk buf tlb)).
    { apply store_ram_split; [exact Hbare | exact Hperm | apply length_word_to_le_bytes]. }
    assert (Hstep : hart_step cfg irqs mtime h (HBus fetch) h').
    { replace fetch with (fetch ++ []) at 1 by apply app_nil_r.
      eapply Step_Store; [exact Hwait | exact Hirq | exact Hfetch |].
      unfold store_scalar_using. fold cs priv va. now rewrite Hlegacy, Hempty. }
    change (fetch ++ map drain_txn buf)
      with (hart_event_txns (HBus fetch) ++ map drain_txn (hart_sbuf h')).
    eapply SeqMacro with (b1 := ram).
    - exact Hempty.
    - now constructor.
    - exact Hfetchbus.
    - exact (proj2 (ram_store_and_drains_same_memory base size va w data ram Hrange Hbound)).
  Qed.
End BareMem.
