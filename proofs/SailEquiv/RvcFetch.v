From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailWordOps Bitfield FetchWordAgreement BareFetch SailFetchControl
  SailFetchPhysical SailBareTranslate SailCheckedRamRead PCBridge ClockBridge RamReadAdapter JumpAlignment RvcDecode.

Import ListNotations.
Open Scope Z_scope.

Local Ltac fetch_control_reg :=
  eapply run_lift_then_catch; [intros; reflexivity |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Local Ltac fetch_control_reg3 :=
  eapply run_lift_then_catch3; [intros; reflexivity |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

(* Copy of the local alignment helper from FetchWordAgreement: the
   generated control path checks bits 0 and 1 and 4-byte alignment. *)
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

(* ------------------------------------------------------------------ *)
(* The RVC branch of the generated fetch control.                      *)
(* ------------------------------------------------------------------ *)

Lemma sail_isRVC_rvc_runs fallback s (half : word16) :
  sail_misa_c_enabled s ->
  bv_extract 0 2 half <> Z_to_bv 2 3 ->
  exists tr, sail_run (with_registers fallback) (Sail.isRVC half) s true s tr.
Proof.
  intros Hc Hneq.
  unfold Sail.isRVC.
  rewrite sail_fetch_low2.
  assert (Hlo : @eq_vec 2 (bv_extract 0 2 half) (Z_to_bv 2 3) = false)
    by (apply eq_vec_false_iff; exact Hneq).
  replace (('b"11") : mword 2) with (Z_to_bv 2 3) by reflexivity.
  assert (Hnot : sail_riscv_types.not
      (@eq_vec 2 (bv_extract 0 2 half) (Z_to_bv 2 3)) = true).
  { rewrite Hlo. reflexivity. }
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.and_boolM (ST.returnM (sail_riscv_types.not
       (@eq_vec 2 (bv_extract 0 2 half) (Z_to_bv 2 3))))
       (Sail.currentlyEnabled ST.Ext_Zca)) s true s tr).
  rewrite Hnot. cbn beta iota zeta.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.and_boolM (ST.returnM true) (Sail.currentlyEnabled ST.Ext_Zca))
    s true s tr).
  apply sail_run_and_boolM_zca_right. exact Hc.
Qed.

(* The control prefix of [Sail.fetch] for a compressed instruction.  The
   [fetch_bytes] physical read and the extension gate are the only
   effectful predecessors of the F_RVC result. *)
Theorem sail_fetch_aligned_rvc_from_bytes base size s s' ram (word : word32) tb trv :
  let pc := sail_pc s in
  @neq_vec 1 (@access_vec_dec 64 pc 0) ('b"0") = false ->
  @neq_vec 1 (@access_vec_dec 64 pc 1) ('b"0") = false ->
  Sail.is_aligned_vaddr (ST.Virtaddr pc) 4 = true ->
  sail_run (registers_and_ram_reads base size)
    (Sail.isRVC (@subrange_vec_dec 32 word 15 0)) (s', ram) true (s', ram) trv ->
  sail_run (registers_and_ram_reads base size)
    (Sail.fetch_bytes pc pc 4) (s, ram)
    (ST.FetchBytes_Success (width := 4) word) (s', ram) tb ->
  exists tr,
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s, ram) (ST.F_RVC (@subrange_vec_dec 32 word 15 0)) (s', ram) tr.
Proof.
  intros pc Hb0 Hb1 Halign Hrvc Hread.
  unfold pc, sail_pc, sail_pc_reg in *.
  unfold Sail.fetch. cbn [Sail.get_config_rvfi].
  eexists.
  fetch_control_reg. fetch_control_reg.
  cbn [Sail.ext_fetch_check_pc]. rewrite mr_seq_return.
  unfold ST.Defs.or_boolM, ST.Defs.and_boolM.
  fetch_control_reg3. rewrite Hb0, mr_bind_return.
  cbn beta iota zeta.
  fetch_control_reg3. rewrite Hb1, mr_bind_return, mr_bind_returnm.
  cbn beta iota zeta.
  fetch_control_reg3. rewrite Halign, mr_bind_return.
  rewrite sail_ziccif_enabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  fetch_control_reg. fetch_control_reg.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hread |].
  cbn beta iota zeta.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hrvc |].
  cbn beta iota zeta.
  constructor.
Qed.

(* ------------------------------------------------------------------ *)
(* General Bare machine-mode profile: an aligned executable 4-byte     *)
(* instruction word whose low half is compressed is fetched as F_RVC.  *)
(* ------------------------------------------------------------------ *)

Theorem sail_fetch_rvc_bare_machine base size s ram r :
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
  bv_extract 0 2 (@subrange_vec_dec 32 (ram_word32 ram pc) 15 0) <> Z_to_bv 2 3 ->
  sail_misa_c_enabled s ->
  exists tr,
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s, ram) (ST.F_RVC (@subrange_vec_dec 32 (ram_word32 ram pc) 15 0))
      (s, ram) tr.
Proof.
  intros pc Hpriv Hrange Hrem Hclint Hsig Hhtif Hmatch Hexec Hpmp Hnon Hc.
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
  destruct (sail_isRVC_rvc_runs reject_effects s
    (@subrange_vec_dec 32 (ram_word32 ram pc) 15 0) Hc Hnon) as [trv Hrv].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hrv)
    as Hrv_ram.
  exact (sail_fetch_aligned_rvc_from_bytes base size s s ram
    (ram_word32 ram pc) tb trv Hb0 Hb1 Halign Hrv_ram Hb).
Qed.

(* ------------------------------------------------------------------ *)
(* Fetch plus symbolic decode.                                         *)
(* ------------------------------------------------------------------ *)

(* A C.ADDI image: the fetched half is compressed, has quadrant 01 and
   funct3 000, the destination is nonzero, and its six-bit immediate and
   destination match the architectural values.  The fetch theorem above
   supplies the actual F_RVC run; the decoder theorem supplies the AST. *)
Theorem sail_fetch_decode_c_addi_bare_machine base size s ram r h imm rd
    (Hfields : rvc_ci_fields h imm rd)
    (Hrd : ST.Regidx rd <> ST.Regidx rvc_x0)
    (Hc : sail_misa_c_enabled s)
    (Hhalf : @subrange_vec_dec 32 (ram_word32 ram (sail_pc s)) 15 0 = h)
    (Hlow : bv_extract 0 2 (@subrange_vec_dec 32 (ram_word32 ram (sail_pc s)) 15 0)
      <> Z_to_bv 2 3)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Hrange : range_contains base size (sail_pc s) W4 = true)
    (Hrem : Z.rem (bv_unsigned (sail_pc s)) 4 = 0)
    (Hclint : bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
      bv_unsigned (sail_pc s) + 4)
    (Hsig : bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
      bv_unsigned (sail_pc s) + 4)
    (Hhtif : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None)
    (Hmatch : Sail.matching_pma_region
      (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
      (ST.Physaddr (sail_pc s)) 4 = Some r)
    (Hexec : ST.PMA_executable (ST.PMA_Region_attributes r) = true)
    (Hpmp : forall i, 0 <= i < 16 ->
      Sail._get_Pmpcfg_ent_A
        (Values.vec_access_dec
          (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
      Z_to_bv 2 0) :
  exists trf trd,
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s, ram) (ST.F_RVC h) (s, ram) trf /\
    sail_run (registers_and_ram_reads base size)
      (Sail.ext_decode_compressed h) (s, ram)
      (ST.C_ADDI (imm, ST.Regidx rd)) (s, ram) trd.
Proof.
  destruct (sail_fetch_rvc_bare_machine base size s ram r
    Hpriv Hrange Hrem Hclint Hsig Hhtif Hmatch Hexec Hpmp Hlow Hc) as [trf Hf].
  rewrite Hhalf in Hf.
  destruct (sail_decode_c_addi_runs reject_effects s h imm rd Hc Hfields Hrd)
    as [trd Hd].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hd)
    as Hd_ram.
  exists trf, trd. split; [exact Hf | exact Hd_ram].
Qed.

Theorem sail_fetch_decode_c_nop_bare_machine base size s ram r h imm
    (Hfields : rvc_ci_fields h imm rvc_x0)
    (Hc : sail_misa_c_enabled s)
    (Hhalf : @subrange_vec_dec 32 (ram_word32 ram (sail_pc s)) 15 0 = h)
    (Hlow : bv_extract 0 2 (@subrange_vec_dec 32 (ram_word32 ram (sail_pc s)) 15 0)
      <> Z_to_bv 2 3)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Hrange : range_contains base size (sail_pc s) W4 = true)
    (Hrem : Z.rem (bv_unsigned (sail_pc s)) 4 = 0)
    (Hclint : bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
      bv_unsigned (sail_pc s) + 4)
    (Hsig : bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
      bv_unsigned (sail_pc s) + 4)
    (Hhtif : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None)
    (Hmatch : Sail.matching_pma_region
      (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
      (ST.Physaddr (sail_pc s)) 4 = Some r)
    (Hexec : ST.PMA_executable (ST.PMA_Region_attributes r) = true)
    (Hpmp : forall i, 0 <= i < 16 ->
      Sail._get_Pmpcfg_ent_A
        (Values.vec_access_dec
          (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
      Z_to_bv 2 0) :
  exists trf trd,
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s, ram) (ST.F_RVC h) (s, ram) trf /\
    sail_run (registers_and_ram_reads base size)
      (Sail.ext_decode_compressed h) (s, ram) (ST.C_NOP imm) (s, ram) trd.
Proof.
  destruct (sail_fetch_rvc_bare_machine base size s ram r
    Hpriv Hrange Hrem Hclint Hsig Hhtif Hmatch Hexec Hpmp Hlow Hc) as [trf Hf].
  rewrite Hhalf in Hf.
  destruct (sail_decode_c_nop_runs reject_effects s h imm Hc Hfields) as [trd Hd].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hd)
    as Hd_ram.
  exists trf, trd. split; [exact Hf | exact Hd_ram].
Qed.
