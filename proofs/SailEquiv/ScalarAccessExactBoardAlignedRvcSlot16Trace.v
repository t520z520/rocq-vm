(** * Slot 16 event safety for a word-aligned compressed fetch from RAM *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  PCBridge ClockBridge RamChunks PmpEquiv BareFetch FetchWordAgreement Bitfield
  SailFetchControl SailPlainRamRead SailByteAssembly SailCheckedRamRead
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed SailRunDeterminism
  HartStateEquiv ScalarAccessPmpSlot16Trace ScalarAccessFetchSlot16Trace RvcFetch JumpAlignment SailPostlude
  ScalarAccessBareTranslationSlot16Trace ScalarAccessExactBoardFetchSlot16Trace
  ScalarAccessBoardExactPma ScalarAccessPaging Sv39EquivPmpScan.

Import ListNotations.
Open Scope Z_scope.

Local Ltac scalar_fetch_reject_extra :=
  intros T e st; destruct st as [registers memory]; reflexivity.

Local Ltac scalar_fetch_one_reg :=
  eapply run_lift_then_catch;
    [scalar_fetch_reject_extra | econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Local Ltac scalar_fetch_prefix_reg :=
  eapply run_lift_then_catch3;
    [scalar_fetch_reject_extra | econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Lemma sail_scalar_zca_slot16_safe_run board s mem :
  sail_misa_c_enabled s ->
  exists trace, sail_run (sail_scalar_physical_effects board) (Sail.currentlyEnabled ST.Ext_Zca)
    (s, mem) true (s, mem) trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intro Hc. eexists. split.
  - unfold Sail.currentlyEnabled. econstructor; [reflexivity|].
    cbn beta iota zeta. unfold sail_misa_c_enabled, sail_misa_reg in Hc.
    rewrite Hc. constructor.
  - repeat constructor.
Qed.

Lemma sail_scalar_isRVC_slot16_safe_run board s mem (half : word16) :
  sail_misa_c_enabled s -> bv_extract 0 2 half <> Z_to_bv 2 3 ->
  exists tr, sail_run (sail_scalar_physical_effects board) (Sail.isRVC half)
    (s, mem) true (s, mem) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros HC Hneq.
  unfold Sail.isRVC. rewrite sail_fetch_low2.
  replace (('b"11") : mword 2) with (Z_to_bv 2 3) by reflexivity.
  assert (Hlo : @eq_vec 2 (bv_extract 0 2 half) (Z_to_bv 2 3) = false)
    by (apply eq_vec_false_iff; exact Hneq).
  assert (Hguard : sail_riscv_types.not (@eq_vec 2 (bv_extract 0 2 half) (Z_to_bv 2 3)) = true).
  { rewrite Hlo. reflexivity. }
  change (exists tr,
    sail_run (sail_scalar_physical_effects board)
      (ST.Defs.and_boolM (ST.returnM (sail_riscv_types.not
        (@eq_vec 2 (bv_extract 0 2 half) (Z_to_bv 2 3))))
        (Sail.currentlyEnabled ST.Ext_Zca)) (s, mem) true (s, mem) tr /\
    Forall scalar_pmp_slot16_event_safe tr).
  rewrite Hguard. cbn beta iota zeta.
  destruct (sail_scalar_zca_slot16_safe_run board s mem HC) as (tz & Hz & Hsafe).
  exists ([] ++ tz). split; [|exact Hsafe].
  unfold ST.Defs.and_boolM. eapply sail_run_bind; [constructor|].
  cbn beta iota zeta. exact Hz.
Qed.

Theorem sail_scalar_fetch_aligned_rvc_from_safe_bytes bcfg mem s s' (word : word32) tb trv :
  let handle := sail_scalar_physical_effects bcfg in
  let pc := sail_pc s in
  Z.rem (bv_unsigned pc) 4 = 0 ->
  sail_run handle (Sail.isRVC (@subrange_vec_dec 32 word 15 0))
    (s', mem) true (s', mem) trv ->
  Forall scalar_pmp_slot16_event_safe trv ->
  sail_run handle (Sail.fetch_bytes pc pc 4) (s, mem)
    (ST.FetchBytes_Success (width := 4) word) (s', mem) tb ->
  Forall scalar_pmp_slot16_event_safe tb ->
  exists tr, sail_run handle (Sail.fetch tt) (s, mem) (ST.F_RVC (@subrange_vec_dec 32 word 15 0)) (s', mem) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros handle pc Hrem Hrvc Hsafe_rvc Hread Hsafe_tb.
  destruct (FetchWordAgreement.aligned4_low_bits pc Hrem) as (Hb0 & Hb1 & Halign).
  unfold pc, sail_pc, PCBridge.sail_pc_reg in *.
  unfold Sail.fetch. cbn [Sail.get_config_rvfi].
  eexists. split.
  - scalar_fetch_one_reg. scalar_fetch_one_reg.
    cbn [Sail.ext_fetch_check_pc]. rewrite mr_seq_return.
    unfold ST.Defs.or_boolM, ST.Defs.and_boolM.
    scalar_fetch_prefix_reg. rewrite Hb0, mr_bind_return.
    cbn beta iota zeta.
    scalar_fetch_prefix_reg. rewrite Hb1, mr_bind_return, mr_bind_returnm.
    cbn beta iota zeta.
    scalar_fetch_prefix_reg. rewrite Halign, mr_bind_return.
    rewrite sail_ziccif_enabled, mr_lift_return, mr_bind_return.
    cbn beta iota zeta.
    scalar_fetch_one_reg. scalar_fetch_one_reg.
    eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hread |].
    cbn beta iota zeta.
    eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hrvc | constructor].
  - repeat first [apply Forall_app; split | assumption | constructor].
Qed.

Theorem sail_scalar_exact_board_aligned_bare_rvc_slot16_safe_run
    ram_size cs priv s rom ram :
  let board := sail_rva20s64_board_config ram_size in
  let pc := sail_pc s in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup sail_priv_reg s = pmp_sail_priv priv ->
  scalar_paging_registers cs priv s ->
  translation_active cs priv = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 (ram_half ram pc) <> Z_to_bv 2 3 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp cs) priv pc W4 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists trace, sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
    (s, mem) (ST.F_RVC (ram_half ram pc)) (s, mem) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board pc mem Hsize Hrel Hlegal Hpriv Hprofile Hbare Halign HC Hcompressed Hrange Hpmp Htable Hhtif.
  destruct (sail_scalar_translate_bare_slot16_safe_run board cs priv pc
    (ST.InstructionFetch tt) s mem Hprofile Hbare eq_refl)
    as (tx & Htx & Hsafe_tx).
  destruct (ScalarAccessExactBoardFetchSlot16Trace.scalar_exact_board_ram_read4_slot16_safe ram_size cs s rom ram pc priv
    Hsize Hrel Hlegal Halign Hrange Hpmp Htable Hhtif) as (tm & Htm & Hsafe_tm).
  destruct (sail_scalar_fetch_bytes4_from_safe_read board mem pc pc s s s
    (ST.Physaddr pc) ST.PBMT_PMA (ram_word32 ram pc) tx tm
    ltac:(rewrite Hpriv; exact Htx) ltac:(rewrite Hpriv; exact Htm) Hsafe_tx Hsafe_tm)
    as (tb & Htb & Hsafe_tb).
  destruct (sail_scalar_isRVC_slot16_safe_run board s mem (ram_half ram pc) HC Hcompressed)
    as (trv & Hrvc & Hsafe_rvc).
  assert (Hlo : @subrange_vec_dec 32 (ram_word32 ram pc) 15 0 = ram_half ram pc).
  { rewrite sail_fetch_low16. unfold ram_word32.
    rewrite (extract_concat_low 16 16), extract_all by lia. reflexivity. }
  destruct (sail_scalar_fetch_aligned_rvc_from_safe_bytes board mem s s (ram_word32 ram pc) tb trv
    Halign ltac:(now rewrite Hlo) Hsafe_rvc Htb Hsafe_tb) as (trace & Hrun & Hsafe).
  rewrite Hlo in Hrun. exists trace. exact (conj Hrun Hsafe).
Qed.

