(** * Slot 16 event safety for ordinary Bare RAM fetch on the exact board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailBareTranslate SailCheckedRamRead SailPhysicalBus SailScalarPhysicalBus
  SailScalarPhysicalBusEmbed SailRunDeterminism RamReadAdapter RamChunks MemComposition
  HartStateEquiv PmpEquiv BareFetch PCBridge ClockBridge IrqEquivTimerProfile
  ScalarAccessBoardExactPma ScalarAccessBoardSourceFetchTotal
  ScalarAccessPmaRangeComposition ScalarFetchPma
  ScalarAccessExactBoardFetchSlot16Trace ScalarAccessSplitFetchSlot16Trace
  ScalarAccessBoardSplitFetch ScalarAccessGeometry JumpAlignment
  RvcFetchPhysical2 SailPlainRamRead SailByteAssembly
  ScalarAccessPmpSlot16Trace ScalarAccessPmpCheckSlot16Trace
  ScalarAccessPmpScan Sv39EquivPmpScan ScalarAccessFetchSlot16Trace
  ScalarAccessExactBoardHalfFetchSlot16Trace ScalarAccessPmpcfgFetchRegisterFrame
  ScalarAccessBareTranslationSlot16Trace ScalarAccessPaging ScalarAccessUpdateMipRegisterFrame.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_scalar_exact_board_aligned_bare_fetch_slot16_safe_trace_and_frame
    ram_size cs priv s rom ram result final trace :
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
  Sail.isRVC (@subrange_vec_dec 32 (ram_word32 ram pc) 15 0) = ST.returnM false ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp cs) priv pc W4 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt) (s, mem) result final trace ->
  final = (s, mem) /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board pc mem Hsize Hrel Hlegal Hpriv Hprofile Hbare Halign Hbase Hrange Hpmp Htable Hhtif Hrun.
  destruct (sail_scalar_translate_bare_slot16_safe_run board cs priv pc
    (ST.InstructionFetch tt) s mem Hprofile Hbare eq_refl)
    as (tx & Htx & Hsafe_tx).
  destruct (ScalarAccessExactBoardFetchSlot16Trace.scalar_exact_board_ram_read4_slot16_safe ram_size cs s rom ram pc priv
    Hsize Hrel Hlegal Halign Hrange Hpmp Htable Hhtif) as (tm & Htm & Hsafe_tm).
  destruct (sail_scalar_fetch_bytes4_from_safe_read board mem pc pc s s s
    (ST.Physaddr pc) ST.PBMT_PMA (ram_word32 ram pc) tx tm
    ltac:(rewrite Hpriv; exact Htx) ltac:(rewrite Hpriv; exact Htm) Hsafe_tx Hsafe_tm)
    as (tb & Htb & Hsafe_tb).
  exact (sail_scalar_aligned_base_fetch_frame board mem s (ram_word32 ram pc) tb
    result final trace Halign Hbase Htb Hsafe_tb Hrun).
Qed.


Theorem sail_scalar_exact_board_half_bare_fetch_slot16_safe_run
    ram_size cs priv s rom ram start va :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup sail_priv_reg s = pmp_sail_priv priv ->
  scalar_paging_registers cs priv s ->
  translation_active cs priv = false ->
  Z.rem (bv_unsigned va) 2 = 0 ->
  range_contains (vb_ram_base board) (vb_ram_size board) va W2 = true ->
  pmp_check (csr_pmp cs) priv va W2 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists tr, sail_run (sail_scalar_physical_effects board) (Sail.fetch_bytes start va 2)
    (s, mem) (ST.FetchBytes_Success (width := 2) (ram_half ram va)) (s, mem) tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros board mem Hsize Hrel Hlegal Hpriv Hprofile Hbare Halign Hrange Hpmp Htable Hhtif.
  destruct (sail_scalar_translate_bare_slot16_safe_run board cs priv va
    (ST.InstructionFetch tt) s mem Hprofile Hbare eq_refl) as (tx & Htx & Hsafe_tx).
  destruct (ScalarAccessExactBoardHalfFetchSlot16Trace.scalar_exact_board_ram_read2_slot16_safe ram_size cs s rom ram va priv
    Hsize Hrel Hlegal Halign Hrange Hpmp Htable Hhtif) as (tm & Htm & Hsafe_tm).
  eapply sail_scalar_fetch_bytes2_from_safe_read with
    (s1 := s) (pa := ST.Physaddr va) (pbmt := ST.PBMT_PMA).
  - rewrite Hpriv. exact Htx.
  - rewrite Hpriv. exact Htm.
  - exact Hsafe_tx.
  - exact Hsafe_tm.
Qed.

Theorem sail_scalar_exact_board_split_bare_fetch_slot16_safe_trace_and_frame
    ram_size cs priv s rom ram result final trace :
  let board := sail_rva20s64_board_config ram_size in
  let pc := PCBridge.sail_pc s in
  let high := bv_add_Z pc 2 in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup sail_priv_reg s = pmp_sail_priv priv ->
  scalar_paging_registers cs priv s ->
  translation_active cs priv = false ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 (ram_half ram pc) = Z_to_bv 2 3 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W2 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) high W2 = true ->
  pmp_check (csr_pmp cs) priv pc W2 AccFetch = true ->
  pmp_check (csr_pmp cs) priv high W2 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt) (s, mem) result final trace ->
  final = (s, mem) /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board pc high mem Hsize Hrel Hlegal Hpriv Hprofile Hbare Hrem Hc Hbase
    Hrange1 Hrange2 Hpmp1 Hpmp2 Htable Hhtif Hrun.
  destruct (RvcFetchPhysical2.mod4_two_low_bits pc Hrem) as (Halign1 & _).
  destruct (ScalarAccessBoardSplitFetch.scalar_split_fetch_half_alignment pc Hrem)
    as (_ & _ & Halign2).
  apply bool_decide_eq_true_1 in Halign2.
  change (bv_unsigned high mod 2 = 0) in Halign2.
  assert (Hrem2 : Z.rem (bv_unsigned high) 2 = 0).
  { rewrite Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 high); lia).
    exact Halign2. }
  destruct (sail_scalar_exact_board_half_bare_fetch_slot16_safe_run ram_size cs priv s rom ram pc pc
    Hsize Hrel Hlegal Hpriv Hprofile Hbare Halign1 Hrange1 Hpmp1 Htable Hhtif)
    as (tlo & Hlo & Hsafe_lo).
  destruct (sail_scalar_exact_board_half_bare_fetch_slot16_safe_run ram_size cs priv s rom ram pc high
    Hsize Hrel Hlegal Hpriv Hprofile Hbare Hrem2 Hrange2 Hpmp2 Htable Hhtif)
    as (thi & Hhi & Hsafe_hi).
  unfold high in Hhi. rewrite <- sail_scalar_address_offset in Hhi.
  destruct (sail_scalar_fetch_halfword_base_from_safe_halves board mem s s s (ram_half ram pc)
    (ST.FetchBytes_Success (width := 2) (ram_half ram high)) tlo thi
    Hrem Hc Hbase eq_refl Hlo Hhi Hsafe_lo Hsafe_hi) as (expected & Hexpected & Hsafe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexpected) as (_ & Hstate & ->).
  exact (conj Hstate Hsafe).
Qed.


Definition scalar_exact_board_bare_ram_fetch_domain ram_size cs priv sampled ram : Prop :=
  let board := sail_rva20s64_board_config ram_size in
  let pc := sail_pc sampled in
  let high := bv_add_Z pc 2 in
  0 < ram_size <= 0x80000000 /\
  R_pmp cs sampled /\
  sv39_pmp_addresses_legal (csr_pmp cs) /\
  scalar_paging_registers cs priv sampled /\
  translation_active cs priv = false /\
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) sampled =
    scalar_exact_board_pma_regions ram_size /\
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) sampled = None /\
  ((Z.rem (bv_unsigned pc) 4 = 0 /\
    Sail.isRVC (@subrange_vec_dec 32 (ram_word32 ram pc) 15 0) = ST.returnM false /\
    range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true /\
    pmp_check (csr_pmp cs) priv pc W4 AccFetch = true) \/
   (Z.rem (bv_unsigned pc) 4 = 2 /\
    sail_misa_c_enabled sampled /\
    bv_extract 0 2 (ram_half ram pc) = Z_to_bv 2 3 /\
    range_contains (vb_ram_base board) (vb_ram_size board) pc W2 = true /\
    range_contains (vb_ram_base board) (vb_ram_size board) high W2 = true /\
    pmp_check (csr_pmp cs) priv pc W2 AccFetch = true /\
    pmp_check (csr_pmp cs) priv high W2 AccFetch = true)).

Lemma scalar_exact_board_bare_ram_fetch_domain_after_update_mip ram_size cs priv s mem s_irq ti ram :
  let board := sail_rva20s64_board_config ram_size in
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  scalar_exact_board_bare_ram_fetch_domain ram_size cs priv s ram ->
  scalar_exact_board_bare_ram_fetch_domain ram_size cs priv (sample_retirement_state s_irq) ram.
Proof.
  intros board Hmisa Hupdate Hdomain.
  unfold scalar_exact_board_bare_ram_fetch_domain in *.
  cbn zeta in *.
  destruct Hdomain as (Hsize & Hrel & Hlegal & Hprofile & Hbare & Htable & Hhtif & Hwidth).
  pose proof (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
    sail_pc_reg Hmisa eq_refl eq_refl Hupdate) as Hpc.
  change (sail_pc (sample_retirement_state s_irq) = sail_pc s) in Hpc.
  rewrite Hpc.
  pose proof (sail_scalar_sample_after_update_mip_preserves_pmp_relation board cs s mem s_irq ti
    Hmisa Hupdate Hrel) as Hrel_sample.
  refine (conj Hsize (conj Hrel_sample (conj Hlegal (conj _ (conj Hbare (conj _ (conj _ _))))))).
  - intros Hnotm.
    specialize (Hprofile Hnotm) as (Hsatp & Hs & Hsxl & Hsatp_mode).
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      (ST.R_bitvector_64 ST.satp) Hmisa eq_refl eq_refl Hupdate).
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      (ST.R_bitvector_64 ST.misa) Hmisa eq_refl eq_refl Hupdate).
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      (ST.R_bitvector_64 ST.mstatus) Hmisa eq_refl eq_refl Hupdate).
    exact (conj Hsatp (conj Hs (conj Hsxl Hsatp_mode))).
  - rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      (ST.R_list_PMA_Region ST.pma_regions) Hmisa eq_refl eq_refl Hupdate).
    exact Htable.
  - rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      (ST.R_option_bitvector_64 ST.htif_tohost_base) Hmisa eq_refl eq_refl Hupdate).
    exact Hhtif.
  - unfold sail_misa_c_enabled in *.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_misa_reg Hmisa eq_refl eq_refl Hupdate).
    exact Hwidth.
Qed.

Theorem sail_scalar_exact_board_bare_fetch_slot16_safe_trace_and_frame
    ram_size cs priv s rom ram result final trace :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  ST.register_lookup sail_priv_reg s = pmp_sail_priv priv ->
  scalar_exact_board_bare_ram_fetch_domain ram_size cs priv s ram ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt) (s, mem) result final trace ->
  final = (s, mem) /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board mem Hpriv Hdomain Hfetch.
  unfold scalar_exact_board_bare_ram_fetch_domain in Hdomain. cbn zeta in Hdomain.
  destruct Hdomain as (Hsize & Hrel & Hlegal & Hprofile & Hbare & Htable & Hhtif & Hwidth).
  destruct Hwidth as [(Halign & Hbase & Hrange & Hpmp) |
      (Hsplit & Hc & Hbase & Hrange1 & Hrange2 & Hpmp1 & Hpmp2)].
  - exact (sail_scalar_exact_board_aligned_bare_fetch_slot16_safe_trace_and_frame
      ram_size cs priv s rom ram result final trace Hsize Hrel Hlegal Hpriv Hprofile Hbare Halign Hbase
      Hrange Hpmp Htable Hhtif Hfetch).
  - exact (sail_scalar_exact_board_split_bare_fetch_slot16_safe_trace_and_frame
      ram_size cs priv s rom ram result final trace Hsize Hrel Hlegal Hpriv Hprofile Hbare Hsplit Hc Hbase
      Hrange1 Hrange2 Hpmp1 Hpmp2 Htable Hhtif Hfetch).
Qed.

