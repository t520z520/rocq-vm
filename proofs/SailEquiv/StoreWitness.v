From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Decode CSR Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro FetchWitness
  SeqMacro StoreBuffer RamDrain RamWriteAdapter.

Import ListNotations.
Open Scope Z_scope.

(* sw x10, 0(x11), storing four distinct bytes at an aligned address. *)
Definition sw_instr := Z_to_bv 32 0x00a5a023.
Definition sw_addr := Z_to_bv 64 0x80000010.
Definition sw_value := Z_to_bv 64 0x12345678.
Definition sw_image :=
  load_bytes_at entry (word_to_le_bytes W4 (zext64 sw_instr)) empty_ram.
Definition sw_after := mem_write_bytes sw_image sw_addr (word_to_le_bytes W4 sw_value).
Definition sw_writes := [(sw_addr, W4, sw_value)].

Definition sw_sail_state :=
  ST.register_set (ST.R_bitvector_64 ST.x11) sw_addr
    (ST.register_set (ST.R_bitvector_64 ST.x10) sw_value fetch_state).
Definition sw_environment :=
  with_plain_ram_writes 0x80000000 0x1000 fetch_bus_environment.
Definition run_sw_macro :=
  run_sail 1024 sw_environment (sail_macro_program 0 false tick_once)
    (sw_sail_state, sw_image).

Definition observe_write_bits (w : RamWrite) :=
  let '(pa, width, value) := w in (bv_unsigned pa, width, bv_unsigned value).

Definition observe_sw (waiting : bool) (sr : ST.regstate * RamState) tr :=
  Some (waiting, sail_pc_counters (fst sr),
    map observe_write_bits (ram_writes 0x80000000 0x1000 tr)).

Example sail_sw_observation :
  observe_run observe_sw run_sw_macro =
    Some (false, (0x80000004, 1, 1), [(0x80000010, W4, 0x12345678)]).
Proof. vm_compute. reflexivity. Qed.

Local Lemma sw_write_list_exact writes :
  map observe_write_bits writes = [(0x80000010, W4, 0x12345678)] ->
  writes = sw_writes.
Proof.
  destruct writes as [|[[pa w] v] [|other writes]]; cbn [map observe_write_bits];
    intro Hobs; try discriminate Hobs.
  injection Hobs as Hpa Hw Hv. subst w.
  assert (pa = sw_addr) as -> by (apply bv_eq; exact Hpa).
  assert (v = sw_value) as -> by (apply bv_eq; exact Hv).
  reflexivity.
Qed.

Lemma sail_sw_macro :
  exists s' tr, sail_macro_step sw_environment 0 false tick_once
    sw_sail_state sw_image false s' sw_after tr /\
    sail_pc_counters s' = (0x80000004, 1, 1) /\
    ram_writes 0x80000000 0x1000 tr = sw_writes.
Proof.
  pose proof sail_sw_observation as Hobs.
  apply observe_run_success in Hobs as (waiting & (s' & ram) & tr & Hrun & Hobs).
  assert (Hw : waiting = false).
  { exact (f_equal (fun o => match o with Some (w, _, _) => w | _ => false end) Hobs). }
  assert (Hregs : sail_pc_counters s' = (0x80000004, 1, 1)).
  { exact (f_equal (fun o => match o with Some (_, rs, _) => rs | _ => (0, 0, 0) end) Hobs). }
  assert (Hwrites : ram_writes 0x80000000 0x1000 tr = sw_writes).
  { apply sw_write_list_exact.
    exact (f_equal (fun o => match o with Some (_, _, ws) => ws | _ => [] end) Hobs). }
  subst waiting.
  assert (Hexec : sail_run sw_environment (sail_macro_program 0 false tick_once)
    (sw_sail_state, sw_image) false (s', ram) tr).
  { eapply run_sail_sound. exact Hrun. }
  pose proof (sail_run_ram_writes _ _ _ fetch_handler_preserves_ram _ _ _ _ _ Hexec) as Hram.
  rewrite Hwrites in Hram.
  change (ram = sw_after) in Hram. subst ram.
  exists s', tr. repeat split; assumption.
Qed.

Definition sw_hart :=
  write_xreg (write_xreg vm_hart (Z_to_bv 5 10) sw_value) (Z_to_bv 5 11) sw_addr.
Definition sw_fetches : list BusTxn :=
  [(BusLoad entry W2 RFetch, BusOk (Z_to_bv 64 0xa023));
   (BusLoad (bv_add_Z entry 2) W2 RFetch, BusOk (Z_to_bv 64 0x00a5))].
Definition sw_buffer := sbuf_enqueue_bytes_aux sw_addr (word_to_le_bytes W4 sw_value).

Lemma hart_sw_enqueues `{FloatOps} :
  exists h', hart_step vm_cfg empty_irq_lines (Z_to_bv 64 0) sw_hart (HBus sw_fetches) h' /\
    hart_sbuf h' = sw_buffer /\ vm_pc_counters h' = (0x80000004, 1, 1).
Proof.
  assert (Hdecode : decode32 sw_instr =
    Some (I_Store W4 (Z_to_bv 5 11) (Z_to_bv 5 10) (Z_to_bv 64 0))).
  { vm_compute. do 2 f_equal; apply bv_eq; reflexivity. }
  assert (Hfetch : exists ic, fetch_instr vm_cfg sw_hart sw_fetches
    (FetchOk 4 sw_instr
      (Some (I_Store W4 (Z_to_bv 5 11) (Z_to_bv 5 10) (Z_to_bv 64 0)))
      (hart_tlb sw_hart) ic)).
  { eexists. rewrite <- Hdecode.
    change sw_instr with (bv_concat 32 (Z_to_bv 16 0x00a5) (Z_to_bv 16 0xa023)).
    unfold sw_fetches.
    eapply Fetch_32Ok with
      (txns1 := [(BusLoad entry W2 RFetch, BusOk (Z_to_bv 64 0xa023))])
      (txns2 := [(BusLoad (bv_add_Z entry 2) W2 RFetch, BusOk (Z_to_bv 64 0x00a5))])
      (lo := Z_to_bv 16 0xa023) (hi := Z_to_bv 16 0x00a5);
      [reflexivity | | reflexivity |].
    all: eapply (FetchHalf_BusOk translate_addr _ _ _ _ _ _ []); [apply Trans_Bare | |];
      vm_compute; try reflexivity; discriminate. }
  destruct Hfetch as [ic Hfetch].
  assert (Hstore : store_chunks vm_cfg (hart_csr sw_hart) (hart_priv sw_hart)
    [] (hart_tlb sw_hart) [(sw_addr, W4)] (word_to_le_bytes W4 sw_value)
    [] (StoreOk sw_buffer (hart_tlb sw_hart))).
  { change (@nil BusTxn) with (@nil BusTxn ++ @nil BusTxn) at 1.
    eapply StoreChunks_Step with (sbuf1 := sw_buffer) (tlb1 := hart_tlb sw_hart).
    - replace (firstn (width_bytes W4) (word_to_le_bytes W4 sw_value))
        with (word_to_le_bytes W4 sw_value)
        by (symmetry; apply firstn_all2; rewrite length_word_to_le_bytes; reflexivity).
      eapply StoreChunk_RamOk with (attrs := pma_ram_attrs).
      + apply Trans_Bare. reflexivity.
      + reflexivity.
      + reflexivity.
      + reflexivity.
    - constructor. }
  eexists. split.
  - replace sw_fetches with (sw_fetches ++ []) by apply app_nil_r.
    eapply Step_Store; [reflexivity | reflexivity | exact Hfetch |].
    assert (Hva : bv_add (read_xreg sw_hart (Z_to_bv 5 11)) (Z_to_bv 64 0) = sw_addr)
      by (apply bv_eq; vm_compute; reflexivity).
    cbn beta zeta. rewrite Hva. exact Hstore.
  - split; reflexivity.
Qed.

Lemma hart_sw_macro `{FloatOps} :
  exists h', hart_seq_macro_step vm_cfg empty_irq_lines (Z_to_bv 64 0)
    (ram_bus_step 0x80000000 0x1000) sw_hart sw_image
    (sw_fetches ++ map drain_txn sw_buffer) h' sw_after /\
    vm_pc_counters h' = (0x80000004, 1, 1).
Proof.
  destruct hart_sw_enqueues as (h' & Hstep & Hbuf & Hregs).
  exists (set_sbuf h' []). split; [|exact Hregs].
  replace (sw_fetches ++ map drain_txn sw_buffer)
    with (hart_event_txns (HBus sw_fetches) ++ map drain_txn (hart_sbuf h'))
    by now rewrite Hbuf.
  eapply SeqMacro with (b1 := sw_image).
  - reflexivity.
  - now constructor.
  - cbn [hart_event_txns]. unfold sw_fetches.
    econstructor; [|econstructor; [|constructor]].
    + replace (Z_to_bv 64 0xa023)
        with (le_bytes_to_word64 (mem_read_bytes sw_image entry 2))
        by (apply bv_eq; vm_compute; reflexivity).
      apply Ram_Load. vm_compute. reflexivity.
    + replace (Z_to_bv 64 0x00a5)
        with (le_bytes_to_word64 (mem_read_bytes sw_image (bv_add_Z entry 2) 2))
        by (apply bv_eq; vm_compute; reflexivity).
      apply Ram_Load. vm_compute. reflexivity.
  - rewrite Hbuf. apply ram_store_and_drains_same_memory; vm_compute; reflexivity.
Qed.

Theorem sw_macro_boundary_agreement `{FloatOps} :
  exists h' s' tr,
    hart_seq_macro_step vm_cfg empty_irq_lines (Z_to_bv 64 0)
      (ram_bus_step 0x80000000 0x1000) sw_hart sw_image
      (sw_fetches ++ map drain_txn sw_buffer) h' sw_after /\
    sail_macro_step sw_environment 0 false tick_once
      sw_sail_state sw_image false s' sw_after tr /\
    vm_pc_counters h' = sail_pc_counters s' /\
    ram_writes 0x80000000 0x1000 tr = sw_writes.
Proof.
  destruct hart_sw_macro as (h' & Hstep & Hvm).
  destruct sail_sw_macro as (s' & tr & Hrun & Hsail & Hwrites).
  exists h', s', tr. repeat split; try assumption. now rewrite Hvm, Hsail.
Qed.
