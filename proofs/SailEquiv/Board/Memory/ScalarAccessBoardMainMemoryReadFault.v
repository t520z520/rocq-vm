(** * A served scalar read inside a board RAM PMA region fails only at PMP *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus
  RunnerSailReducedCoverage ScalarAccessSourceGeometry.

Open Scope Z_scope.

Local Lemma scalar_ram_range_checks_contained base size cs eff pa len attrs :
  base <= bv_unsigned pa ->
  bv_unsigned pa + Z.of_nat len <= base + size ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  Forall (fun '(addr, w, _) => range_contains base size addr w = true)
    (scalar_physical_checks cs eff AccLoad pa len attrs).
Proof.
  intros Hlo Hhi Hwrap.
  unfold scalar_physical_checks. rewrite Forall_map, Forall_forall.
  intros i Hi. apply in_seq in Hi as [_ Hi].
  set (w := scalar_uniform_width pa len) in *.
  set (bytes := width_bytes w) in *.
  assert (Hcover : (len / bytes * bytes = len)%nat)
    by exact (scalar_uniform_width_covers pa len).
  assert (Hindex : (i * bytes + bytes <= len)%nat) by nia.
  apply Nat2Z.inj_le in Hindex. rewrite Nat2Z.inj_add in Hindex.
  unfold range_contains, width_bytes_Z. fold w bytes.
  rewrite bv_add_Z_unsigned, bv_wrap_small.
  - apply bool_decide_true. lia.
  - pose proof (bv_unsigned_in_range 64 pa). lia.
Qed.

Local Lemma scalar_read_chunks_served_in_range_denied base size sbuf checks reads fault ram :
  scalar_read_chunks sbuf checks reads (inr fault) ->
  Forall (fun '(addr, w, _) => range_contains base size addr w = true) checks ->
  bus_txns_step (ram_bus_step base size) reads ram ram ->
  scalar_first_denied checks = Some fault.
Proof.
  intro Hchunks.
  remember (inr fault) as result eqn:Hresult in Hchunks.
  revert fault Hresult.
  induction Hchunks as [|pa w rest|pa w rest|pa w rest value txns result Hchunks IH];
    intros fault Hresult Hrange Hbus; try discriminate.
  - now injection Hresult as <-.
  - inversion Hrange as [|check tail Hfirst Hrest]; subst.
    inversion Hbus as [|req resp suffix initial middle final Hhead Htail]; subst.
    inversion Hhead; subst. cbn beta iota in Hfirst. congruence.
  - destruct result as [bytes|failure]; cbn in Hresult; try discriminate.
    injection Hresult as <-.
    inversion Hrange as [|check tail Hfirst Hrest]; subst.
    inversion Hbus as [|req resp suffix initial middle final Hhead Htail]; subst.
    assert (Hsame : middle = ram) by (inversion Hhead; reflexivity).
    subst middle. exact (IH failure eq_refl Hrest Htail).
Qed.

Theorem scalar_exact_board_served_main_memory_load_chunk_fault
    ram_size cs eff pa len attrs reads fault ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  0 < ram_size <= 0x80000000 ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa len attrs) reads (inr fault) ->
  bus_txns_step (ram_bus_step base size) reads ram ram ->
  sail_physical_byte_range base size pa len = true /\
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len attrs) = Some fault.
Proof.
  intros board cfg base size Hsize Hpma Hmain Hchunks Hbus.
  destruct (runner_sail_main_memory_pma_bounds ram_size 0 pa (Z.of_nat len) AccLoad false false
    attrs Hpma Hmain) as (Hlo & Hhi).
  change (base <= bv_unsigned pa) in Hlo.
  change (bv_unsigned pa + Z.of_nat len <= base + size) in Hhi.
  assert (Hwrap : bv_unsigned pa + Z.of_nat len < bv_modulus 64).
  { change (bv_unsigned pa + Z.of_nat len <= 0x80000000 + ram_size) in Hhi.
    change (bv_unsigned pa + Z.of_nat len < 18446744073709551616). lia. }
  split.
  - unfold sail_physical_byte_range. apply bool_decide_true. now split.
  - eapply scalar_read_chunks_served_in_range_denied; [exact Hchunks| |exact Hbus].
    now apply scalar_ram_range_checks_contained.
Qed.
