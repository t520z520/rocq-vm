From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Decode CSR Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro FetchWitness
  SeqMacro RamChunks BareFetch BareMemMacro RamReadAdapter XRegBridge.

Import ListNotations.
Open Scope Z_scope.

Definition lw_instr := Z_to_bv 32 0x0005a603. (* lw x12, 0(x11) *)
Definition lw_addr := Z_to_bv 64 0x80000011.
Definition lw_image :=
  load_bytes_at lw_addr (word_to_le_bytes W4 (Z_to_bv 64 0x89abcdef))
    (load_bytes_at entry (word_to_le_bytes W4 (zext64 lw_instr)) empty_ram).
Definition lw_reg : reg_id := Z_to_bv 5 12.
Definition lw_reads := map (ram_read_txn lw_image RData) (split_access_chunks lw_addr W4).
Definition lw_fetches := fetch32_txns lw_image entry.
Definition lw_vm := write_xreg vm_hart (Z_to_bv 5 11) lw_addr.
Definition lw_sail := sail_xwrite fetch_state (Z_to_bv 5 11) lw_addr.
Definition lw_environment := with_plain_ram_reads 0x80000000 0x1000 fetch_bus_environment.
Definition run_lw :=
  run_sail 1024 lw_environment (sail_macro_program 0 false tick_once) (lw_sail, lw_image).

Definition observe_data_read (t : BusTxn) : list (Z * AccessWidth * Z) :=
  match t with
  | (BusLoad pa w RData, BusOk d) => [(bv_unsigned pa, w, bv_unsigned d)]
  | _ => []
  end.

Definition observe_data_bytes (t : BusTxn) : list (Z * Z) :=
  map (fun '(pa, b) => (bv_unsigned pa, bv_unsigned b)) (data_read_bytes t).

Definition observe_lw (waiting : bool) (sr : ST.regstate * RamState) tr :=
  let s := fst sr in
  let reads := ram_reads 0x80000000 0x1000 tr in
  Some (waiting, sail_pc_counters s, bv_unsigned (sail_xread s lw_reg),
    flat_map observe_data_read reads, flat_map observe_data_bytes reads).

Definition lw_vm_reads : list (Z * AccessWidth * Z) :=
  [(0x80000011, W1, 0xef); (0x80000012, W2, 0xabcd); (0x80000014, W1, 0x89)].
Definition lw_sail_reads : list (Z * AccessWidth * Z) :=
  [(0x80000011, W1, 0xef); (0x80000012, W1, 0xcd);
   (0x80000013, W1, 0xab); (0x80000014, W1, 0x89)].
Definition lw_expected_bytes : list (Z * Z) :=
  [(0x80000011, 0xef); (0x80000012, 0xcd); (0x80000013, 0xab); (0x80000014, 0x89)].
Definition lw_expected_value : Z := 0xffffffff89abcdef.

Example sail_lw_observation :
  observe_run observe_lw run_lw =
    Some (false, (0x80000004, 1, 1), lw_expected_value, lw_sail_reads, lw_expected_bytes).
Proof. vm_compute. reflexivity. Qed.

Lemma sail_lw_macro :
  exists s' tr, sail_macro_step lw_environment 0 false tick_once
    lw_sail lw_image false s' lw_image tr /\
    sail_pc_counters s' = (0x80000004, 1, 1) /\
    bv_unsigned (sail_xread s' lw_reg) = lw_expected_value /\
    flat_map observe_data_bytes (ram_reads 0x80000000 0x1000 tr) = lw_expected_bytes /\
    bus_txns_step (ram_bus_step 0x80000000 0x1000) (ram_reads 0x80000000 0x1000 tr)
      lw_image lw_image.
Proof.
  pose proof sail_lw_observation as Hobs.
  apply observe_run_success in Hobs as (waiting & (s' & ram) & tr & Hrun & Hobs).
  assert (Hw : waiting = false).
  { exact (f_equal (fun o => match o with Some (w, _, _, _, _) => w | _ => false end) Hobs). }
  assert (Hregs : sail_pc_counters s' = (0x80000004, 1, 1)).
  { exact (f_equal (fun o => match o with Some (_, rs, _, _, _) => rs | _ => (0, 0, 0) end) Hobs). }
  assert (Hvalue : bv_unsigned (sail_xread s' lw_reg) = lw_expected_value).
  { exact (f_equal (fun o => match o with Some (_, _, d, _, _) => d | _ => 0 end) Hobs). }
  assert (Htrace : flat_map observe_data_bytes (ram_reads 0x80000000 0x1000 tr) = lw_expected_bytes).
  { exact (f_equal (fun o => match o with Some (_, _, _, _, t) => t | _ => [] end) Hobs). }
  subst waiting.
  assert (Hexec : sail_run lw_environment (sail_macro_program 0 false tick_once)
    (lw_sail, lw_image) false (s', ram) tr).
  { eapply run_sail_sound. exact Hrun. }
  destruct (sail_run_plain_ram_reads _ _ _ fetch_handler_preserves_ram _ _ _ _ _ Hexec)
    as [Hbus Hsame].
  change (ram = lw_image) in Hsame. subst ram.
  exists s', tr. repeat split; assumption.
Qed.

Example vm_lw_read_observation :
  flat_map observe_data_read lw_reads = lw_vm_reads.
Proof. vm_compute. reflexivity. Qed.

Example vm_lw_byte_observation :
  flat_map observe_data_bytes lw_reads = lw_expected_bytes.
Proof. vm_compute. reflexivity. Qed.

Lemma vm_lw_macro `{FloatOps} :
  exists h', hart_seq_macro_step vm_cfg empty_irq_lines (Z_to_bv 64 0)
    (ram_bus_step 0x80000000 0x1000) lw_vm lw_image
    (lw_fetches ++ lw_reads) h' lw_image /\
    vm_pc_counters h' = (0x80000004, 1, 1) /\
    bv_unsigned (read_xreg h' lw_reg) = lw_expected_value.
Proof.
  assert (Hfetch : exists ic,
    fetch_instr vm_cfg lw_vm lw_fetches
      (FetchOk 4 (ram_word32 lw_image entry) (decode32 (ram_word32 lw_image entry))
        (hart_tlb lw_vm) ic) /\
    bus_txns_step (ram_bus_step 0x80000000 0x1000) lw_fetches lw_image lw_image).
  { apply fetch32_bare_ram; cbv zeta.
    all: try solve [vm_compute; reflexivity].
    all: split; vm_compute; try reflexivity; discriminate. }
  destruct Hfetch as (ic & Hfetch & Hfetchbus).
  assert (Hdecode : decode32 (ram_word32 lw_image entry) =
    Some (I_Load W4 true lw_reg (Z_to_bv 5 11) (Z_to_bv 64 0))).
  { vm_compute. do 2 f_equal; apply bv_eq; reflexivity. }
  rewrite Hdecode in Hfetch.
  pose proof (bare_integer_load_macro vm_cfg empty_irq_lines (Z_to_bv 64 0)
    0x80000000 0x1000 lw_vm lw_image lw_fetches 4 (ram_word32 lw_image entry)
    (hart_tlb lw_vm) ic W4 true lw_reg (Z_to_bv 5 11) (Z_to_bv 64 0)
    eq_refl eq_refl eq_refl Hfetch Hfetchbus) as Hmacro.
  cbv zeta in Hmacro.
  assert (Hva : bv_add (read_xreg lw_vm (Z_to_bv 5 11)) (Z_to_bv 64 0) = lw_addr)
    by (apply bv_eq; vm_compute; reflexivity).
  rewrite Hva in Hmacro.
  assert (Hperm : Forall (ram_permission vm_cfg (hart_csr lw_vm) (hart_priv lw_vm) AccLoad)
      (split_access_chunks lw_addr W4)).
  { change (Forall (ram_permission vm_cfg (hart_csr lw_vm) (hart_priv lw_vm) AccLoad)
      [(lw_addr, W1); (Z_to_bv 64 0x80000012, W2); (Z_to_bv 64 0x80000014, W1)]).
    repeat constructor; exists pma_ram_attrs; split; reflexivity. }
  assert (Hrange : Forall (fun '(addr, width) => range_contains 0x80000000 0x1000 addr width = true)
      (split_access_chunks lw_addr W4)) by (repeat constructor).
  specialize (Hmacro eq_refl eq_refl Hperm Hrange).
  eexists. split; [exact Hmacro | repeat split; vm_compute; reflexivity].
Qed.

Theorem lw_macro_boundary_agreement `{FloatOps} :
  exists h' s' tr,
    hart_seq_macro_step vm_cfg empty_irq_lines (Z_to_bv 64 0)
      (ram_bus_step 0x80000000 0x1000) lw_vm lw_image
      (lw_fetches ++ lw_reads) h' lw_image /\
    sail_macro_step lw_environment 0 false tick_once
      lw_sail lw_image false s' lw_image tr /\
    vm_pc_counters h' = sail_pc_counters s' /\
    read_xreg h' lw_reg = sail_xread s' lw_reg /\
    flat_map observe_data_bytes lw_reads =
      flat_map observe_data_bytes (ram_reads 0x80000000 0x1000 tr).
Proof.
  destruct vm_lw_macro as (h' & Hvm & Hpc & Hval).
  destruct sail_lw_macro as (s' & tr & Hsail & Hpc' & Hval' & Hreads & _).
  exists h', s', tr. repeat split; try assumption.
  - now rewrite Hpc, Hpc'.
  - apply bv_eq. now rewrite Hval, Hval'.
  - now rewrite vm_lw_byte_observation, Hreads.
Qed.
