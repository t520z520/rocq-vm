(** * Compressed instruction fetch from one translated halfword *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PCBridge ClockBridge
  SailFetchControl JumpAlignment FetchWordAgreement BareFetch RamChunks FenceEquiv
  ScalarAccessPmaRangeComposition RvcDecode RvcFetch RvcFetchPhysical2
  ScalarAccessBoardTranslationProfile ScalarAccessBoardHalfFetchFromSource ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan.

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

Theorem sail_scalar_fetch_halfword_rvc board mem s fetched lo t_low :
  let pc := sail_pc s in
  let handle := sail_scalar_physical_effects board in
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  sail_misa_c_enabled fetched ->
  bv_extract 0 2 lo <> Z_to_bv 2 3 ->
  sail_run handle (Sail.fetch_bytes pc pc 2)
    (s, mem) (ST.FetchBytes_Success (width := 2) lo) (fetched, mem) t_low ->
  exists tr, sail_run handle (Sail.fetch tt) (s, mem) (ST.F_RVC lo) (fetched, mem) tr.
Proof.
  intros pc handle Hrem Hcm Hcm' Hlo Hread.
  destruct (sail_isRVC_rvc_runs reject_effects fetched lo Hcm' Hlo) as (tr & Hrvc0).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hrvc0) as Hrvc.
  destruct (RvcFetchPhysical2.mod4_two_low_bits pc Hrem) as (_ & Hb0 & Hb1 & Halign).
  destruct (sail_zca_check_runs reject_effects s Hcm) as (tz & Hz).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hz) as Hzca.
  unfold pc, sail_pc, sail_pc_reg in *.
  unfold Sail.fetch. cbn [Sail.get_config_rvfi].
  eexists.
  scalar_fetch_one_reg. scalar_fetch_one_reg.
  cbn [Sail.ext_fetch_check_pc]. rewrite mr_seq_return.
  unfold ST.Defs.or_boolM, ST.Defs.and_boolM.
  scalar_fetch_prefix_reg. rewrite Hb0, mr_bind_return.
  cbn beta iota zeta.
  scalar_fetch_prefix_reg. rewrite Hb1, mr_bind_return.
  cbn beta iota zeta.
  eapply run_lift_then_catch2; [scalar_fetch_reject_extra | exact Hzca |].
  cbn beta iota zeta. change (sail_riscv_types.not true) with false.
  rewrite mr_bind_return.
  cbn beta iota zeta.
  scalar_fetch_prefix_reg. rewrite Halign, mr_bind_return.
  cbn beta iota zeta.
  scalar_fetch_one_reg. scalar_fetch_one_reg.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hread |].
  cbn beta iota zeta.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hrvc |].
  constructor.
Qed.

Theorem scalar_sail_board_rvc_fetch_from_source ram_size hid h s rom ram pa tlb' walk :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let lo := ram_half ram pa in
  let ic := icache_insert_half (hart_icache h) pa lo in
  let txns := walk ++ [ram_read_txn ram RFetch (pa, W2)] in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  is_compressed lo = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) walk ram ram ->
  range_contains base size pa W2 = true ->
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
  fetch_instr_direct cfg h txns (FetchOk 2 (BitOps.zext32 lo) (decode16 lo) tlb' ic) /\
  bus_txns_step (ram_bus_step base size) txns ram ram /\
  exists fetched trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_RVC lo) (fetched, mem) trace /\
    R_hart (set_tlb h tlb') fetched /\
    R_scalar_direct_translation_cache tlb' fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv base size mem lo ic txns Hsize Hrel Hcache Hpaging Hsatp
    Hcontrols Hlegal Hrem Hc Hcomp Htranslate Hwalk Hrange Hpmp.
  destruct (RvcFetchPhysical2.mod4_two_low_bits pc Hrem) as (Hrem2 & _).
  assert (Hnonnegative : 0 <= bv_unsigned pc) by apply bv_unsigned_in_range.
  assert (Hmod : bv_unsigned pc mod 2 = 0)
    by (rewrite <- Z.rem_mod_nonneg by lia; exact Hrem2).
  assert (Hbit : bv_bit pc 0 = false).
  { unfold bv_bit. change (Z.testbit (bv_unsigned pc) 0 = false).
    rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 1 0) by lia.
    change (2 ^ 1) with 2. now rewrite Hmod. }
  assert (Halign : is_aligned pc W2 = true) by (unfold is_aligned; now apply bool_decide_true).
  destruct (scalar_sail_board_half_fetch_from_source ram_size hid h s rom ram
    (hart_icache h) pc pa tlb' walk Hsize Hrel Hcache Hpaging Hsatp Hcontrols
    Hlegal Halign Htranslate Hwalk Hrange Hpmp)
    as (Hsrc & Hbus & fetched & tf & Hread & Hhart & Hcache' & Hframe).
  split; [econstructor; eassumption|]. split; [exact Hbus|].
  assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
  assert (Hc' : sail_misa_c_enabled fetched).
  { unfold sail_misa_c_enabled in *. now rewrite Hframe by discriminate. }
  assert (Hlo : bv_extract 0 2 lo <> Z_to_bv 2 3).
  { intro Hlow. unfold is_compressed in Hcomp. rewrite Hlow in Hcomp. discriminate. }
  destruct (sail_scalar_fetch_halfword_rvc board mem s fetched lo tf ltac:(now rewrite Hpc)
    Hc Hc' Hlo ltac:(now rewrite Hpc)) as (tr & Hrun).
  exists fetched, tr. split; [exact Hrun|]. split; [exact Hhart|]. now split.
Qed.
