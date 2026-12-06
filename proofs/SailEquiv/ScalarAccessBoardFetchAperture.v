(** * Low-half and word fetch protection at a word-aligned physical address *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart CSR PMP Sv39 Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPlainRamRead SailPhysicalBus SailScalarPhysicalBus BareFetch RamChunks
  ScalarAccessFetchWordProtection ScalarAccessTranslatedAlignment.

Open Scope Z_scope.

Lemma scalar_board_fetch_aligned_word_aperture ram_size pa :
  let board := sail_rva20s64_board_config ram_size in
  ram_size mod 4 = 0 ->
  is_aligned pa W4 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W2 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W4 = true.
Proof.
  intros board Hsize Halign Hrange.
  unfold is_aligned in Halign. apply bool_decide_eq_true_1 in Halign.
  change (bv_unsigned pa mod 4 = 0) in Halign.
  change (range_contains 0x80000000 ram_size pa W2 = true) in Hrange.
  change (range_contains 0x80000000 ram_size pa W4 = true).
  now rewrite (scalar_board_word_range_matches_low_half ram_size pa Hsize Halign).
Qed.

(** At the fixed target RAM size, low-half RAM/PMP permission supplies both
    checks for the generated word request. The statement also applies to
    any smaller word-aligned board aperture. *)
Lemma scalar_board_fetch_aligned_word_checks ram_size cs priv pa :
  let board := sail_rva20s64_board_config ram_size in
  0 < ram_size <= 0x80000000 ->
  ram_size mod 4 = 0 ->
  is_aligned pa W4 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W2 = true ->
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W4 = true /\
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true.
Proof.
  intros board Hsize Hsize_aligned Halign Hrange Hpmp.
  split; [now apply scalar_board_fetch_aligned_word_aperture|].
  unfold is_aligned in Halign. apply bool_decide_eq_true_1 in Halign.
  change (bv_unsigned pa mod 4 = 0) in Halign.
  unfold range_contains in Hrange.
  apply bool_decide_eq_true_1 in Hrange as [_ Hhi].
  change (bv_unsigned pa + 2 <= 0x80000000 + ram_size) in Hhi.
  assert (Hbound : bv_unsigned pa + 4 < bv_modulus 64).
  { change (bv_unsigned pa + 4 < 18446744073709551616). lia. }
  now rewrite (proj1 (scalar_pmp_word_fetch_matches_halves
    (csr_pmp cs) priv pa Halign Hbound)).
Qed.

Corollary scalar_board_fetch_translated_word_checks ram_size hid cs priv va pa tlb tlb' walk :
  let board := sail_rva20s64_board_config ram_size in
  0 < ram_size <= 0x80000000 ->
  ram_size mod 4 = 0 ->
  Z.rem (bv_unsigned va) 4 = 0 ->
  translate_addr_direct (board_to_platform_cfg board hid)
    cs tlb priv AccFetch va walk (TransOk pa tlb') ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W2 = true ->
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W4 = true /\
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true.
Proof.
  intros board Hsize Hsize_aligned Halign Htranslate Hrange Hpmp.
  assert (Hva : is_aligned va W4 = true).
  { unfold is_aligned. apply bool_decide_true.
    change (bv_unsigned va mod 4 = 0).
    rewrite <- Z.rem_mod_nonneg; [exact Halign|apply bv_unsigned_in_range|lia]. }
  assert (Hpa : is_aligned pa W4 = true)
    by (eapply translate_addr_direct_success_preserves_alignment; eassumption).
  exact (scalar_board_fetch_aligned_word_checks ram_size cs priv pa
    Hsize Hsize_aligned Hpa Hrange Hpmp).
Qed.

Lemma scalar_board_fetch_aligned_word_aperture_tail_witness :
  let board := sail_rva20s64_board_config 6 in
  let pa := Z_to_bv 64 0x80000004 in
  is_aligned pa W4 = true /\
  range_contains (vb_ram_base board) (vb_ram_size board) pa W2 = true /\
  range_contains (vb_ram_base board) (vb_ram_size board) pa W4 = false.
Proof. vm_compute. repeat split. Qed.

(** For arbitrary RAM contents the source low-half transaction succeeds,
    while the typed Sail word request sees a physical bus error. *)
Theorem scalar_board_halfword_tail_fetch_bus_disagrees s rom ram :
  let board := sail_rva20s64_board_config 6 in
  let pa := Z_to_bv 64 0x80000004 in
  let mem := mkSailPhysicalMemory rom ram in
  let request := sail_plain_ram_request PlainFetch pa W4 in
  ram_bus_step (vb_ram_base board) (vb_ram_size board) (BusLoad pa W2 RFetch) ram
    (BusOk (le_bytes_to_word64 (mem_read_bytes ram pa 2))) ram /\
  sail_scalar_physical_effects board _ (SI.MemRead request) (s, mem) =
    Some (inr tt, (s, mem)).
Proof.
  intros board pa mem request. split.
  - apply Ram_Load. exact (proj1 (proj2 scalar_board_fetch_aligned_word_aperture_tail_witness)).
  - change (sail_physical_effects board _ (SI.MemRead request) (s, mem) =
      Some (inr tt, (s, mem))).
    apply (sail_physical_load_outside_board board s mem request W4 RFetch false);
      vm_compute; reflexivity.
Qed.

(** A compressed source instruction in the final two bytes is fetched
    successfully under Bare translation and source PMP permission.  The
    generated side's word request at the same physical address fails. *)
Corollary scalar_board_compressed_tail_fetch_aperture h s rom ram :
  let board := sail_rva20s64_board_config 6 in
  let cfg := board_to_platform_cfg board 0 in
  let pa := Z_to_bv 64 0x80000004 in
  let lo := ram_half ram pa in
  let mem := mkSailPhysicalMemory rom ram in
  let request := sail_plain_ram_request PlainFetch pa W4 in
  let txns := (ram_read_txn ram RFetch (pa, W2) :: nil)%list in
  hart_pc h = pa ->
  translation_active (hart_csr h) (hart_priv h) = false ->
  pmp_check (csr_pmp (hart_csr h)) (hart_priv h) pa W2 AccFetch = true ->
  is_compressed lo = true ->
  fetch_instr_direct cfg h txns
    (FetchOk 2 (BitOps.zext32 lo) (decode16 lo) (hart_tlb h)
      (icache_insert_half (hart_icache h) pa lo)) /\
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) txns ram ram /\
  sail_scalar_physical_effects board _ (SI.MemRead request) (s, mem) =
    Some (inr tt, (s, mem)).
Proof.
  intros board cfg pa lo mem request txns Hpc Hbare Hpmp Hcompressed.
  destruct (scalar_board_halfword_tail_fetch_bus_disagrees s rom ram) as [Hbus Hsail].
  split.
  - apply Fetch_Compressed; [rewrite Hpc; reflexivity| |exact Hcompressed].
    unfold txns, lo, ram_half, ram_read_txn.
    eapply FetchHalf_BusOk with (txns := nil) (pa := pa).
    + rewrite Hpc. now apply TransDirect_Bare.
    + exact Hpmp.
    + unfold cfg, board, pa. vm_compute. discriminate.
  - split; [|exact Hsail].
    unfold txns, ram_read_txn. econstructor; [exact Hbus|constructor].
Qed.
