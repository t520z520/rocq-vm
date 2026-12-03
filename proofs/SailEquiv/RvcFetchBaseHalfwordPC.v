From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart Decode FloatOps IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailWordOps Bitfield FetchWordAgreement BareFetch SailFetchControl
  SailFetchPhysical SailBareTranslate SailCheckedRamRead SailPlainRamRead
  MemComposition RamChunks RamReadAdapter PCBridge ClockBridge JumpAlignment
  RvcDecode RvcFetch RvcComposition RvcFetchHalfwordPC RvcFetchPhysical2.

Import ListNotations.
Open Scope Z_scope.

Local Ltac fetch_control_reg :=
  eapply run_lift_then_catch; [intros; reflexivity |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Local Ltac fetch_control_reg3 :=
  eapply run_lift_then_catch3; [intros; reflexivity |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

(* ------------------------------------------------------------------ *)
(* The generated non-wide, non-compressed branch: one low halfword,    *)
(* a false isRVC check, then a second halfword at PC+2, assembled as    *)
(* F_Base (concat_vec ihi ilo).                                         *)
(* ------------------------------------------------------------------ *)

Theorem sail_fetch_base_halfword_from_bytes base size s ram (ilo ihi : word16)
    tb thi :
  let pc := sail_pc s in
  @neq_vec 1 (@access_vec_dec 64 pc 0) ('b"0") = false ->
  @neq_vec 1 (@access_vec_dec 64 pc 1) ('b"0") = true ->
  Sail.is_aligned_vaddr (ST.Virtaddr pc) 4 = false ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 ilo = Z_to_bv 2 3 ->
  sail_run (registers_and_ram_reads base size)
    (Sail.fetch_bytes pc pc 2) (s, ram)
    (ST.FetchBytes_Success (width := 2) ilo) (s, ram) tb ->
  sail_run (registers_and_ram_reads base size)
    (Sail.fetch_bytes pc (@add_vec_int 64 pc 2) 2) (s, ram)
    (ST.FetchBytes_Success (width := 2) ihi) (s, ram) thi ->
  exists tr,
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s, ram) (ST.F_Base (bv_concat 32 ihi ilo)) (s, ram) tr.
Proof.
  intros pc Hb0 Hb1 Halign Hcm Hbase Hlo Hhi.
  destruct (sail_zca_check_runs reject_effects s Hcm) as [tz Hz].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hz)
    as Hzca.
  unfold pc, sail_pc, sail_pc_reg in *.
  unfold Sail.fetch. cbn [Sail.get_config_rvfi].
  eexists.
  fetch_control_reg. fetch_control_reg.
  cbn [Sail.ext_fetch_check_pc]. rewrite mr_seq_return.
  unfold ST.Defs.or_boolM, ST.Defs.and_boolM.
  fetch_control_reg3. rewrite Hb0, mr_bind_return.
  cbn beta iota zeta.
  fetch_control_reg3. rewrite Hb1, mr_bind_return.
  cbn beta iota zeta.
  eapply run_lift_then_catch2; [intros; reflexivity | exact Hzca |].
  cbn beta iota zeta.
  change (sail_riscv_types.not true) with false.
  rewrite mr_bind_return.
  cbn beta iota zeta.
  fetch_control_reg3. rewrite Halign, mr_bind_return.
  cbn beta iota zeta.
  fetch_control_reg. fetch_control_reg.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hlo |].
  cbn beta iota zeta.
  assert (Hrvc : sail_run (registers_and_ram_reads base size)
    (Sail.isRVC ilo) (s, ram) false (s, ram) nil).
  { rewrite (sail_isRVC_base_word ilo Hbase). constructor. }
  eapply run_lift_then_catch; [intros; reflexivity | exact Hrvc |].
  cbn beta iota zeta.
  fetch_control_reg. fetch_control_reg.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hhi |].
  cbn beta iota zeta.
  constructor.
Qed.

(* ------------------------------------------------------------------ *)
(* The same real width-2 read at an arbitrary address, not just at the  *)
(* architectural PC.  Needed for the second halfword at PC+2.           *)
(* ------------------------------------------------------------------ *)

Theorem sail_fetch_bytes2_bare_machine_from base size s ram r
    (start addr : word64) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  range_contains base size addr W2 = true ->
  Z.rem (bv_unsigned addr) 2 = 0 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned addr + 2 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned addr + 2 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr addr) 2 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0) ->
  exists tb,
    sail_run (registers_and_ram_reads base size) (Sail.fetch_bytes start addr 2)
      (s, ram) (ST.FetchBytes_Success (width := 2)
        (sail_plain_ram_payload ram addr W2)) (s, ram) tb.
Proof.
  intros Hpriv Hrange Hrem Hclint Hsig Hhtif Hmatch Hexec Hpmp.
  assert (Heff : exists te,
    sail_run (registers_and_ram_reads base size)
      (Sail.effectivePrivilege sail_fetch_access
        (ST.register_lookup sail_mstatus_reg s)
        (ST.register_lookup sail_priv_reg s))
      (s, ram) ST.Machine (s, ram) te).
  { rewrite Hpriv, effectivePrivilege_ifetch. eexists. constructor. }
  destruct Heff as [te He].
  destruct (translateAddr_machine_bare_runs base size s ram addr) as [tx Hx].
  assert (Hremw : Z.rem (bv_unsigned addr) (width_bytes_Z W2) = 0).
  { change (width_bytes_Z W2) with 2. exact Hrem. }
  destruct (sail_mem_read_ifetch_bare_machine base size s ram addr W2 r
    Hrange Hremw Hclint Hsig Hhtif Hmatch Hexec Hpmp) as [tm Hm].
  destruct (sail_fetch_bytes2_from_read base size start addr s s s s ram
    ST.Machine (ST.Physaddr addr) ST.PBMT_PMA
    (sail_plain_ram_payload ram addr W2) te tx tm He Hx Hm) as [tb Hb].
  exists tb. exact Hb.
Qed.

(* ------------------------------------------------------------------ *)
(* Alignment facts for a PC that is 2 modulo 4.                        *)
(* ------------------------------------------------------------------ *)

Local Lemma mod4_two_low_bits_base (pc : word64) :
  Z.rem (bv_unsigned pc) 4 = 2 ->
  Z.rem (bv_unsigned pc) 2 = 0 /\
  @neq_vec 1 (@access_vec_dec 64 pc 0) ('b"0") = false /\
  @neq_vec 1 (@access_vec_dec 64 pc 1) ('b"0") = true /\
  Sail.is_aligned_vaddr (ST.Virtaddr pc) 4 = false.
Proof.
  intro Hrem4.
  assert (Hmod : bv_unsigned pc mod 4 = 2).
  { rewrite Z.rem_mod_nonneg in Hrem4
      by (pose proof (bv_unsigned_in_range 64 pc); lia).
    exact Hrem4. }
  assert (Hq : bv_unsigned pc = 4 * (bv_unsigned pc / 4) + 2).
  { pose proof (Z.div_mod (bv_unsigned pc) 4 ltac:(lia)) as Hd.
    rewrite Hmod in Hd. lia. }
  assert (Hdiv2 : bv_unsigned pc / 2 = 2 * (bv_unsigned pc / 4) + 1).
  { assert (Ha2 : bv_unsigned pc = 2 * (2 * (bv_unsigned pc / 4) + 1)) by lia.
    symmetry.
    exact (Z.div_unique_exact (bv_unsigned pc) 2
      (2 * (bv_unsigned pc / 4) + 1) ltac:(lia) Ha2). }
  assert (Hmod2 : bv_unsigned pc mod 2 = 0).
  { pose proof (Z.div_mod (bv_unsigned pc) 2 ltac:(lia)) as Hd.
    rewrite Hdiv2 in Hd. lia. }
  assert (Hbit1mod : (bv_unsigned pc / 2) mod 2 = 1).
  { rewrite Hdiv2.
    replace (2 * (bv_unsigned pc / 4) + 1)
      with (1 + (bv_unsigned pc / 4) * 2) by lia.
    rewrite Z.mod_add by lia. reflexivity. }
  split; [|split; [|split]].
  - rewrite Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pc); lia).
    exact Hmod2.
  - unfold neq_vec, access_vec_dec, Values.access_mword_dec,
      MachineWord.MachineWord.slice.
    apply Bool.negb_false_iff, bool_decide_eq_true, bv_eq. cbn.
    rewrite bv_extract_unsigned, Z.shiftr_0_r.
    change (bv_wrap 1 (bv_unsigned pc) = 0).
    change (bv_wrap 1 (bv_unsigned pc)) with (bv_unsigned pc mod 2).
    exact Hmod2.
  - unfold neq_vec, access_vec_dec, Values.access_mword_dec,
      MachineWord.MachineWord.slice.
    apply Bool.negb_true_iff, eq_vec_false_iff. intro Heq.
    apply (f_equal bv_unsigned) in Heq. cbn in Heq.
    rewrite bv_extract_unsigned, Z.shiftr_div_pow2 in Heq by lia.
    change ((bv_unsigned pc / 2) mod 2 = 0) in Heq.
    rewrite Hbit1mod in Heq. discriminate Heq.
  - unfold Sail.is_aligned_vaddr, Sail.bits_of_virtaddr,
      Operators_mwords.uint, MachineWord.MachineWord.word_to_N. cbn.
    rewrite Z2N.id by apply bv_unsigned_in_range.
    rewrite Hrem4. reflexivity.
Qed.

Local Lemma rem_add_two_of_rem_two (a : Z) :
  0 <= a -> Z.rem a 2 = 0 -> Z.rem (a + 2) 2 = 0.
Proof.
  intros Ha H.
  rewrite Z.rem_mod_nonneg in H by lia.
  rewrite Z.rem_mod_nonneg by lia.
  replace (a + 2) with (a + 1 * 2) by lia.
  rewrite Z.mod_add by lia. exact H.
Qed.

Local Lemma ram_half_not_compressed_low2 ram (pc : paddr) :
  is_compressed (ram_half ram pc) = false ->
  bv_extract 0 2 (ram_half ram pc) = Z_to_bv 2 3.
Proof.
  intro Hnc.
  unfold is_compressed in Hnc.
  rewrite Bool.negb_false_iff, bool_decide_eq_true in Hnc.
  apply bv_eq. exact Hnc.
Qed.

(* ------------------------------------------------------------------ *)
(* Actual symbolic F_Base fetch from real W2 reads of both halfwords.  *)
(* The first half is at PC, the second at the generated PC+2 address.   *)
(* The packed result is exactly [ram_word32].                          *)
(* ------------------------------------------------------------------ *)

Theorem sail_fetch_base_halfword_bare_machine_physical base size s ram r rhi :
  let pc := sail_pc s in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  sail_misa_c_enabled s ->
  range_contains base size pc W2 = true ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  bv_unsigned pc + 2 < bv_modulus 64 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned pc + 2 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned pc + 2 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pc) 2 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0) ->
  range_contains base size (bv_add_Z pc 2) W2 = true ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr (bv_add_Z pc 2)) 2 = Some rhi ->
  ST.PMA_executable (ST.PMA_Region_attributes rhi) = true ->
  is_compressed (ram_half ram pc) = false ->
  exists tr,
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s, ram) (ST.F_Base (ram_word32 ram pc)) (s, ram) tr.
Proof.
  intros pc Hpriv Hcm Hrange Hrem4 Hnowrap Hclint Hsig Hhtif Hmatch Hexec Hpmp
    Hrange_hi Hmatch_hi Hexec_hi Hnc.
  assert (Hnoncomp : bv_extract 0 2 (ram_half ram pc) = Z_to_bv 2 3)
    by (apply ram_half_not_compressed_low2; exact Hnc).
  subst pc.
  destruct (mod4_two_low_bits_base (sail_pc s) Hrem4)
    as (Hrem2 & Hb0 & Hb1 & Halign).
  destruct (sail_fetch_bytes2_bare_machine_from base size s ram r
    (sail_pc s) (sail_pc s) Hpriv Hrange Hrem2 Hclint Hsig Hhtif Hmatch Hexec Hpmp)
    as [tb1 Hread1].
  rewrite sail_plain_ram_payload_half in Hread1.
  assert (Hhi_unsigned :
      bv_unsigned (bv_add_Z (sail_pc s) 2) = bv_unsigned (sail_pc s) + 2).
  { rewrite bv_add_Z_unsigned. apply bv_wrap_small.
    change (0 <= bv_unsigned (sail_pc s) + 2 < bv_modulus 64).
    pose proof (bv_unsigned_in_range 64 (sail_pc s)); lia. }
  assert (Hclint_hi : bv_unsigned Sail.plat_clint_base +
      bv_unsigned Sail.plat_clint_size < bv_unsigned (bv_add_Z (sail_pc s) 2) + 2).
  { rewrite Hhi_unsigned. lia. }
  assert (Hsig_hi : bv_unsigned Sail.plat_sig_base +
      bv_unsigned Sail.plat_sig_size < bv_unsigned (bv_add_Z (sail_pc s) 2) + 2).
  { rewrite Hhi_unsigned. lia. }
  assert (Hrem2_hi : Z.rem (bv_unsigned (bv_add_Z (sail_pc s) 2)) 2 = 0).
  { rewrite Hhi_unsigned.
    apply rem_add_two_of_rem_two.
    - pose proof (bv_unsigned_in_range 64 (sail_pc s)); lia.
    - exact Hrem2. }
  destruct (sail_fetch_bytes2_bare_machine_from base size s ram rhi
    (sail_pc s) (bv_add_Z (sail_pc s) 2) Hpriv Hrange_hi Hrem2_hi
    Hclint_hi Hsig_hi Hhtif Hmatch_hi Hexec_hi Hpmp) as [tb2 Hread2].
  rewrite sail_plain_ram_payload_half in Hread2.
  assert (Haddr2 : @add_vec_int 64 (sail_pc s) 2 = bv_add_Z (sail_pc s) 2).
  { change (bv_add (sail_pc s) (Z_to_bv 64 2) = bv_add_Z (sail_pc s) 2).
    apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity. }
  rewrite <- Haddr2 in Hread2.
  assert (Hbridge : bv_concat 32 (ram_half ram (bv_add_Z (sail_pc s) 2))
      (ram_half ram (sail_pc s)) = ram_word32 ram (sail_pc s)).
  { reflexivity. }
  destruct (sail_fetch_base_halfword_from_bytes base size s ram
    (ram_half ram (sail_pc s)) (ram_half ram (bv_add_Z (sail_pc s) 2))
    tb1 tb2 Hb0 Hb1 Halign Hcm Hnoncomp Hread1 Hread2) as [tr Hfetch].
  exists tr. rewrite Hbridge in Hfetch. exact Hfetch.
Qed.

(* ------------------------------------------------------------------ *)
(* Bridge from the two real W2 payloads to the packed word, and to the *)
(* Hart split-fetch transaction list.                                  *)
(* ------------------------------------------------------------------ *)

Lemma ram_word32_split_payloads ram (pc : paddr) :
  ram_word32 ram pc =
    bv_concat 32 (sail_plain_ram_payload ram (bv_add_Z pc 2) W2)
      (sail_plain_ram_payload ram pc W2).
Proof.
  rewrite !sail_plain_ram_payload_half. reflexivity.
Qed.

Lemma fetch32_txns_split ram (pc : paddr) :
  fetch32_txns ram pc =
    [ram_read_txn ram RFetch (pc, W2);
     ram_read_txn ram RFetch (bv_add_Z pc 2, W2)].
Proof. reflexivity. Qed.
