From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SeqMacro
  PCBridge XRegBridge ClockBridge DecodedBaseALU DecodeEquiv_OpImm BareFetch FetchWitness
  RamReadAdapter ActiveOpImm SailRunDeterminism.
From RocqVMProofs.SailEquiv Require SailIrqUpdate.

Import ListNotations.
Open Scope Z_scope.

Definition addi_fixture_hart := init_hart_state entry (Z_to_bv 64 0) 0.
Definition addi_fixture_sail :=
  ST.register_set SailIrqUpdate.r_mtimecmp (Z_to_bv 64 1) fetch_state.

Definition addi_fixture_ram :=
  load_bytes_at entry (map (Z_to_bv 8) [0x13; 0x06; 0xf0; 0xff]) empty_ram.

Definition addi_fixture_imm := Z_to_bv 12 0xfff.
Definition addi_fixture_rs := Z_to_bv 5 0.
Definition addi_fixture_rd := Z_to_bv 5 12.
Definition addi_fixture_word := encode_opimm ST.ADDI addi_fixture_imm addi_fixture_rs addi_fixture_rd.

Local Ltac solve_concrete_reg r z remaining :=
  lazymatch remaining with
  | O => lia
  | S ?n =>
    let He := fresh in
    destruct (Z.eq_dec (bv_unsigned r) z) as [He|He];
    [replace r with (Z_to_bv 5 z) by (apply bv_eq; symmetry; exact He);
     apply bv_eq; vm_compute; reflexivity |
     let zp := eval vm_compute in (z + 1) in solve_concrete_reg r zp n]
  end.

Lemma addi_fixture_matches : R_opimm_initial addi_fixture_hart addi_fixture_sail.
Proof.
  constructor.
  2: { intro r. pose proof (bv_unsigned_in_range 5 r) as Hr.
       change (0 <= bv_unsigned r < 32) in Hr.
       solve_concrete_reg r 0 32%nat. }
  all: try split; try apply bv_eq; vm_compute; reflexivity.
Qed.

Lemma addi_fixture_quiescent : sail_irqs_quiescent addi_fixture_sail.
Proof. constructor; try apply bv_eq; vm_compute; reflexivity. Qed.

Lemma addi_fixture_word_matches : ram_word32 addi_fixture_ram entry = addi_fixture_word.
Proof. vm_compute. reflexivity. Qed.

Definition addi_sampled_sail := sample_retirement_state (quiescent_irq_state addi_fixture_sail).

Local Definition observe_addi_fetch r (_ : ST.regstate * RamState) tr :=
  match r with
  | ST.F_Base bits =>
      Some (bv_unsigned bits, forallb sail_event_not_register_write tr, fetch_reads tr)
  | _ => None
  end.

Local Lemma addi_fetch_observation :
  observe_run observe_addi_fetch
    (run_sail 1024 (registers_and_ram_reads 0x80000000 0x1000)
      (Sail.fetch tt) (addi_sampled_sail, addi_fixture_ram)) =
    Some (0xfff00613, true, [(0x80000000, 4%N)]).
Proof. vm_compute. reflexivity. Qed.

Lemma addi_fixture_fetch :
  exists tr,
    sail_run (registers_and_ram_reads 0x80000000 0x1000)
      (Sail.fetch tt) (addi_sampled_sail, addi_fixture_ram) (ST.F_Base addi_fixture_word)
      (addi_sampled_sail, addi_fixture_ram) tr /\
    fetch_reads tr = [(0x80000000, 4%N)].
Proof.
  pose proof addi_fetch_observation as Ho.
  apply observe_run_success in Ho as (res & sr' & tr & Heval & Hobs).
  destruct res as [|bits| |]; try discriminate Hobs.
  injection Hobs as Hbits Hreads_only Hwidth.
  assert (Hb : bits = addi_fixture_word).
  { apply bv_eq. exact Hbits. }
  subst bits.
  pose proof (run_sail_sound _ _ _ _ _ _ _ Heval) as Hrun.
  pose proof (register_ram_read_trace_preserves_state _ _ _ _ _ _ _ _ Hrun Hreads_only)
    as Hsame.
  subst sr'. exists tr. now split.
Qed.

Theorem addi_actual_macro_agrees `{FloatOps} :
  exists ic s' tr,
    let h' := retire_base_alu addi_fixture_hart
      (BaseImm ST.ADDI addi_fixture_imm addi_fixture_rs) addi_fixture_rd
      (hart_tlb addi_fixture_hart) ic 4 in
    hart_seq_macro_step vm_cfg empty_irq_lines (Z_to_bv 64 0)
      (ram_bus_step 0x80000000 0x1000) addi_fixture_hart addi_fixture_ram
      (fetch32_txns addi_fixture_ram entry) h' addi_fixture_ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads 0x80000000 0x1000 reject_effects))
      0 false (fun _ => true) addi_fixture_sail addi_fixture_ram false s' addi_fixture_ram tr /\
    bus_txns_step (ram_bus_step 0x80000000 0x1000) (ram_reads 0x80000000 0x1000 tr)
      addi_fixture_ram addi_fixture_ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    vm_pc_counters h' = (0x80000004, 1, 1) /\
    bv_unsigned (read_xreg h' addi_fixture_rd) = 0xffffffffffffffff /\
    bv_unsigned (ST.register_lookup sail_mtime_reg s') = 1.
Proof.
  destruct addi_fixture_fetch as [tf [Hf _]].
  assert (Hfetch : exists tr, sail_run (registers_and_ram_reads 0x80000000 0x1000)
      (Sail.fetch tt) (addi_sampled_sail, addi_fixture_ram) (ST.F_Base addi_fixture_word)
      (addi_sampled_sail, addi_fixture_ram) tr) by now exists tf.
  assert (Hplo : fetch_permission vm_cfg (hart_csr addi_fixture_hart) (hart_priv addi_fixture_hart) entry)
    by (split; [reflexivity | discriminate]).
  assert (Hphi : fetch_permission vm_cfg (hart_csr addi_fixture_hart) (hart_priv addi_fixture_hart)
    (bv_add_Z entry 2)) by (split; [reflexivity | discriminate]).
  destruct (opimm_bare_quiescent_macro vm_cfg empty_irq_lines (Z_to_bv 64 0)
    addi_fixture_hart addi_fixture_sail 0x80000000 0x1000 addi_fixture_ram 0 false
    ST.ADDI addi_fixture_imm addi_fixture_rs addi_fixture_rd addi_fixture_matches
    addi_fixture_quiescent eq_refl eq_refl eq_refl addi_fixture_word_matches eq_refl eq_refl
    Hplo Hphi eq_refl eq_refl Hfetch)
    as (ic & s' & tr & Hhart & Hsail & Hreads & Hpc & Hreg & Hctr & Hmtime).
  exists ic, s', tr. cbv zeta.
  split; [exact Hhart |]. split; [exact Hsail |].
  split; [exact Hreads |].
  split; [exact Hpc |]. split; [exact Hreg |]. split; [exact Hctr |].
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity | now rewrite Hmtime].
Qed.

Corollary addi_actual_sail_observation `{FloatOps} waiting s' ram' tr :
  sail_macro_step (with_registers_and_bus (with_plain_ram_reads 0x80000000 0x1000 reject_effects))
    0 false (fun _ => true) addi_fixture_sail addi_fixture_ram waiting s' ram' tr ->
  waiting = false /\
  ram' = addi_fixture_ram /\
  sail_pc_counters s' = (0x80000004, 1, 1) /\
  bv_unsigned (sail_xread s' addi_fixture_rd) = 0xffffffffffffffff /\
  bv_unsigned (ST.register_lookup sail_mtime_reg s') = 1.
Proof.
  intro Hrun.
  destruct addi_actual_macro_agrees as
    (ic & expected & te & _ & Hsail & _ & Hpc & Hreg & Hctr & Hnums & Hrd & Htime).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hsail)
    as (-> & -> & -> & _).
  split; [reflexivity |]. split; [reflexivity |].
  split; [|split; [now rewrite <- Hreg | exact Htime]].
  destruct Hctr as [Hcy Hir].
  unfold R_pc, sail_pc in Hpc.
  change ((bv_unsigned (ST.register_lookup sail_pc_reg expected),
    bv_unsigned (ST.register_lookup sail_mcycle_reg expected),
    bv_unsigned (ST.register_lookup sail_minstret_reg expected)) = (0x80000004, 1, 1)).
  now rewrite <- Hpc, <- Hcy, <- Hir.
Qed.
