From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Decode CSR Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro FetchWitness SeqMacro StoreBuffer.

Import ListNotations.
Open Scope Z_scope.

(* csrrwi x0, mcountinhibit, 4 sets IR from zero to one. *)
Definition inhibit_instr := Z_to_bv 32 0x32025073.
Definition inhibit_ram := load_bytes_at entry
  (word_to_le_bytes W4 (zext64 inhibit_instr)) empty_ram.

Definition run_inhibit_macro :=
  run_sail 1024 fetch_bus_environment (sail_macro_program 0 false tick_once)
    (fetch_state, inhibit_ram).

Definition observe_inhibit (waiting : bool) (sr : ST.regstate * RamState)
    (_ : list (SI.iEvent (fun _ => ST.exception))) :=
  let s := fst sr in
  Some (waiting, sail_pc_counters s,
        bv_unsigned (ST.register_lookup (ST.R_bitvector_32 ST.mcountinhibit) s)).

Example sail_counts_the_inhibit_write :
  observe_run observe_inhibit run_inhibit_macro =
    Some (false, (0x80000004, 1, 1), 4).
Proof. vm_compute. reflexivity. Qed.

Definition inhibit_fetches : list BusTxn :=
  [(BusLoad entry W2 RFetch, BusOk (Z_to_bv 64 0x5073));
   (BusLoad (bv_add_Z entry 2) W2 RFetch, BusOk (Z_to_bv 64 0x3202))].

Example hart_counts_the_inhibit_write `{FloatOps} :
  exists h', hart_step vm_cfg empty_irq_lines (Z_to_bv 64 0) vm_hart
      (HBus inhibit_fetches) h' /\
    vm_pc_counters h' = (0x80000004, 1, 1) /\
    csr_mcountinhibit (hart_csr h') = Z_to_bv 32 4 /\ hart_sbuf h' = [].
Proof.
  assert (Hdecode : decode32 inhibit_instr =
    Some (I_CSRImm CsrRW rvc_x0 (Z_to_bv 5 4) (Z_to_bv 12 0x320))).
  { vm_compute. do 2 f_equal; apply bv_eq; reflexivity. }
  assert (Hfetch : exists ic,
    fetch_instr vm_cfg vm_hart inhibit_fetches
      (FetchOk 4 inhibit_instr
        (Some (I_CSRImm CsrRW rvc_x0 (Z_to_bv 5 4) (Z_to_bv 12 0x320)))
        (hart_tlb vm_hart) ic)).
  { eexists.
    rewrite <- Hdecode.
    change inhibit_instr with (bv_concat 32 (Z_to_bv 16 0x3202) (Z_to_bv 16 0x5073)).
    unfold inhibit_fetches.
    eapply Fetch_32Ok with
      (txns1 := [(BusLoad entry W2 RFetch, BusOk (Z_to_bv 64 0x5073))])
      (txns2 := [(BusLoad (bv_add_Z entry 2) W2 RFetch, BusOk (Z_to_bv 64 0x3202))])
      (lo := Z_to_bv 16 0x5073) (hi := Z_to_bv 16 0x3202);
      [reflexivity | | reflexivity |].
    all: eapply (FetchHalf_BusOk translate_addr _ _ _ _ _ _ []); [apply Trans_Bare | |];
      vm_compute; try reflexivity; discriminate. }
  destruct Hfetch as [ic Hfetch].
  eexists. split.
  - eapply Step_CSR with (op := CsrRW) (rd := rvc_x0)
      (csr := Z_to_bv 12 0x320) (src_v := Z_to_bv 64 4)
      (do_write := true) (old_v := Z_to_bv 64 0);
      [reflexivity | reflexivity | exact Hfetch | | reflexivity | reflexivity].
    right. exists (Z_to_bv 5 4). repeat split; reflexivity.
  - repeat split; try reflexivity. apply bv_eq. vm_compute. reflexivity.
Qed.

Example hart_inhibit_write_macro `{FloatOps} :
  exists h', hart_seq_macro_step vm_cfg empty_irq_lines (Z_to_bv 64 0)
    (ram_bus_step 0x80000000 0x1000) vm_hart inhibit_ram inhibit_fetches h' inhibit_ram /\
    vm_pc_counters h' = (0x80000004, 1, 1) /\
    csr_mcountinhibit (hart_csr h') = Z_to_bv 32 4.
Proof.
  destruct hart_counts_the_inhibit_write as (h' & Hstep & Hpc & Hcsr & Hempty).
  exists (set_sbuf h' []). split; [|now split].
  replace inhibit_fetches with (hart_event_txns (HBus inhibit_fetches)
    ++ map drain_txn (hart_sbuf h')) by now rewrite Hempty, app_nil_r.
  eapply SeqMacro with (b1 := inhibit_ram).
  - reflexivity.
  - now constructor.
  - cbn [hart_event_txns]. unfold inhibit_fetches.
    econstructor; [|econstructor; [|constructor]].
    + replace (Z_to_bv 64 0x5073)
        with (le_bytes_to_word64 (mem_read_bytes inhibit_ram entry 2))
        by (apply bv_eq; vm_compute; reflexivity).
      apply Ram_Load. vm_compute. reflexivity.
    + replace (Z_to_bv 64 0x3202)
        with (le_bytes_to_word64 (mem_read_bytes inhibit_ram (bv_add_Z entry 2) 2))
        by (apply bv_eq; vm_compute; reflexivity).
      apply Ram_Load. vm_compute. reflexivity.
  - rewrite Hempty. constructor.
Qed.

Theorem inhibit_write_macro_agreement `{FloatOps} :
  exists h' s' tr,
    hart_seq_macro_step vm_cfg empty_irq_lines (Z_to_bv 64 0)
      (ram_bus_step 0x80000000 0x1000) vm_hart inhibit_ram inhibit_fetches h' inhibit_ram /\
    sail_macro_step fetch_bus_environment 0 false tick_once
      fetch_state inhibit_ram false s' inhibit_ram tr /\
    vm_pc_counters h' = (0x80000004, 1, 1) /\
    sail_pc_counters s' = (0x80000004, 1, 1).
Proof.
  destruct hart_inhibit_write_macro as (h' & Hvm & Hregs & _).
  pose proof sail_counts_the_inhibit_write as Hcomputed.
  apply observe_run_success in Hcomputed as
    (waiting & (s' & ram) & tr & Hrun & Hobs).
  assert (Hw : waiting = false).
  { exact (f_equal (fun o => match o with Some (w, _, _) => w | _ => false end) Hobs). }
  assert (Hsail : sail_pc_counters s' = (0x80000004, 1, 1)).
  { exact (f_equal (fun o => match o with Some (_, rs, _) => rs | _ => (0, 0, 0) end) Hobs). }
  subst waiting.
  assert (Hexec : sail_run fetch_bus_environment (sail_macro_program 0 false tick_once)
    (fetch_state, inhibit_ram) false (s', ram) tr).
  { eapply run_sail_sound. exact Hrun. }
  apply fetch_run_preserves_ram in Hexec as Hram. subst ram.
  exists h', s', tr. split; [exact Hvm |].
  split.
  - exact Hexec.
  - now split.
Qed.
