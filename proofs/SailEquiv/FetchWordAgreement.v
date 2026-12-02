From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailByteAssembly SailFetchBridge SailFetchControl BareFetch FetchWitness
  RamReadAdapter Bitfield PCBridge ClockBridge SailFetchPhysical SailPlainRamRead
  SailBareTranslate SailCheckedRamRead.

Import ListNotations.
Open Scope Z_scope.

Theorem sf_sail_word_agrees ram pa :
  sf_sail_word ram pa = ram_word32 ram pa.
Proof.
  apply sf_sail_word_ram_word32_of_payload.
  unfold sf_sail_word.
  set (raw := Z_to_bv 32 (little_endian_to_bv 8 (mem_read_bytes ram pa 4))).
  change (@update_subrange_vec_dec 32 (Sail.zeros' 32) 31 0
    (Sail.from_bytes_le 4 (@ST.Defs.bytes_of_bv 4 raw)) = raw).
  now rewrite sail_from_bytes_le4_roundtrip, sail_update_full32.
Qed.

Local Ltac solve_fetch_slice :=
  unfold subrange_vec_dec; rewrite autocast_refl; unfold to_word_idx;
  rewrite MachineWord.cast_idx_refl; reflexivity.

Lemma sail_fetch_low16 (word : word32) :
  @subrange_vec_dec 32 word 15 0 = bv_extract 0 16 word.
Proof. solve_fetch_slice. Qed.

Lemma sail_fetch_low2 (half : word16) :
  @subrange_vec_dec 16 half 1 0 = bv_extract 0 2 half.
Proof. solve_fetch_slice. Qed.

Lemma sail_isRVC_base_word (half : word16) :
  bv_extract 0 2 half = Z_to_bv 2 3 ->
  Sail.isRVC half = ST.returnM false.
Proof.
  intro H. unfold Sail.isRVC. rewrite sail_fetch_low2, H. reflexivity.
Qed.

(* Noncompressed classification does not require querying Ext_Zca: the
   generated short-circuit guard is already false on low bits 0b11. *)
Corollary sail_isRVC_ram_word_base ram pa :
  bv_extract 0 2 (ram_word32 ram pa) = Z_to_bv 2 3 ->
  Sail.isRVC (@subrange_vec_dec 32 (sf_sail_word ram pa) 15 0) = ST.returnM false.
Proof.
  intro Hlo.
  rewrite sf_sail_word_agrees, sail_fetch_low16. unfold ram_word32 in *.
  rewrite (extract_concat_low 16 16), extract_all by lia.
  rewrite (extract_concat_low 16 16) in Hlo by lia.
  now apply sail_isRVC_base_word.
Qed.

(* No byte-order or contents premise: the fixture physical read returns
   the handwritten word for every RAM image. Control/permissions outside
   the fixture are not implied by this theorem. *)
Corollary sail_fetch_bytes_word_agreement ram :
  exists tr,
    sail_run (registers_and_ram_reads 0x80000000 0x1000)
      (Sail.fetch_bytes entry entry 4)
      (fetch_state, ram) (ST.FetchBytes_Success (width := 4) (ram_word32 ram entry))
      (fetch_state, ram) tr /\
    fetch_reads tr = [(bv_unsigned entry, 4%N)] /\
    bus_txns_step (ram_bus_step 0x80000000 0x1000)
      (ram_reads 0x80000000 0x1000 tr) ram ram.
Proof.
  destruct (sail_fetch_bytes_physical ram) as (tr & Hr & Ht).
  rewrite sf_sail_word_agrees in Hr. now exists tr.
Qed.

Lemma fixture_sail_pc : sail_pc fetch_state = entry.
Proof. reflexivity. Qed.

Theorem sail_fetch_base_fixture_agrees ram :
  bv_extract 0 2 (ram_word32 ram entry) = Z_to_bv 2 3 ->
  exists tr,
    sail_run (registers_and_ram_reads 0x80000000 0x1000) (Sail.fetch tt)
      (fetch_state, ram) (ST.F_Base (ram_word32 ram entry)) (fetch_state, ram) tr.
Proof.
  intros Hlo.
  destruct (sail_fetch_bytes_word_agreement ram) as (tb & Hb & _).
  apply (sail_fetch_aligned_base_from_bytes _ _ _ _ _ _ tb).
  - rewrite fixture_sail_pc. exact sf_entry_bit0.
  - rewrite fixture_sail_pc. exact sf_entry_bit1.
  - rewrite fixture_sail_pc. exact sf_entry_aligned.
  - rewrite <- sf_sail_word_agrees. now apply sail_isRVC_ram_word_base.
  - now rewrite fixture_sail_pc.
Qed.

Lemma sail_plain_ram_payload_ram_word32 ram pc :
  sail_plain_ram_payload ram pc W4 = ram_word32 ram pc.
Proof.
  unfold sail_plain_ram_payload.
  rewrite ram_word32_wide_payload.
  reflexivity.
Qed.

Local Lemma aligned4_low_bits (pc : word64) :
  Z.rem (bv_unsigned pc) 4 = 0 ->
  @neq_vec 1 (@access_vec_dec 64 pc 0) ('b"0") = false /\
  @neq_vec 1 (@access_vec_dec 64 pc 1) ('b"0") = false /\
  Sail.is_aligned_vaddr (ST.Virtaddr pc) 4 = true.
Proof.
  intro Hrem.
  assert (Hmod : bv_unsigned pc mod 4 = 0).
  { rewrite Z.rem_mod_nonneg in Hrem by (pose proof (bv_unsigned_in_range 64 pc); lia). exact Hrem. }
  assert (Hq : bv_unsigned pc = 4 * (bv_unsigned pc / 4)).
  { pose proof (Z.div_mod (bv_unsigned pc) 4 ltac:(lia)) as Hd. rewrite Hmod in Hd. lia. }
  split; [|split].
  - unfold neq_vec, access_vec_dec, Values.access_mword_dec, MachineWord.MachineWord.slice.
    apply Bool.negb_false_iff, bool_decide_eq_true, bv_eq. cbn.
    rewrite bv_extract_unsigned, Z.shiftr_0_r.
    change (bv_wrap 1 (bv_unsigned pc) = 0).
    change (bv_wrap 1 (bv_unsigned pc)) with (bv_unsigned pc mod 2).
    rewrite Hq. replace (4 * (bv_unsigned pc / 4)) with ((2 * (bv_unsigned pc / 4)) * 2) by lia.
    apply Z_mod_mult.
  - unfold neq_vec, access_vec_dec, Values.access_mword_dec, MachineWord.MachineWord.slice.
    apply Bool.negb_false_iff, bool_decide_eq_true, bv_eq. cbn.
    rewrite bv_extract_unsigned, Z.shiftr_div_pow2 by lia.
    change (bv_wrap 1 (bv_unsigned pc / 2) = 0).
    change (bv_wrap 1 (bv_unsigned pc / 2)) with ((bv_unsigned pc / 2) mod 2).
    rewrite Hq. replace (4 * (bv_unsigned pc / 4)) with (((bv_unsigned pc / 4) * 2) * 2) by lia.
    rewrite Z_div_mult by lia. apply Z_mod_mult.
  - unfold Sail.is_aligned_vaddr, Sail.bits_of_virtaddr,
      Operators_mwords.uint, MachineWord.MachineWord.word_to_N. cbn.
    rewrite Z2N.id by apply bv_unsigned_in_range.
    rewrite Hrem. reflexivity.
Qed.

Theorem sail_fetch_base_bare_machine base size s ram r :
  let pc := sail_pc s in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  range_contains base size pc W4 = true ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pc + 4 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pc + 4 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pc) 4 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0) ->
  bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3 ->
  exists tr,
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s, ram) (ST.F_Base (ram_word32 ram pc)) (s, ram) tr.
Proof.
  intros pc Hpriv Hrange Hrem Hclint Hsig Hhtif Hmatch Hexec Hpmp Hnon.
  destruct (aligned4_low_bits pc Hrem) as (Hb0 & Hb1 & Halign).
  assert (Heff : exists te,
    sail_run (registers_and_ram_reads base size)
      (Sail.effectivePrivilege SailFetchPhysical.sail_fetch_access
        (ST.register_lookup sail_mstatus_reg s)
        (ST.register_lookup sail_priv_reg s))
      (s, ram) ST.Machine (s, ram) te).
  { rewrite Hpriv, effectivePrivilege_ifetch. eexists. constructor. }
  destruct Heff as [te He].
  destruct (translateAddr_machine_bare_runs base size s ram pc) as [tx Hx].
  destruct (sail_mem_read4_ifetch_bare_machine base size s ram pc r
    Hrange Hrem Hclint Hsig Hhtif Hmatch Hexec Hpmp) as [tm Hm].
  rewrite sail_plain_ram_payload_ram_word32 in Hm.
  destruct (sail_fetch_bytes4_from_read base size pc pc s s s s ram
    ST.Machine (ST.Physaddr pc) ST.PBMT_PMA (ram_word32 ram pc) te tx tm He Hx Hm)
    as [tb Hb].
  apply (sail_fetch_aligned_base_from_bytes base size s s ram (ram_word32 ram pc) tb
    Hb0 Hb1 Halign).
  - rewrite sail_fetch_low16. unfold ram_word32.
    rewrite (extract_concat_low 16 16), extract_all by lia.
    apply sail_isRVC_base_word.
    unfold ram_word32 in Hnon.
    rewrite (extract_concat_low 16 16) in Hnon by lia.
    exact Hnon.
  - exact Hb.
Qed.
