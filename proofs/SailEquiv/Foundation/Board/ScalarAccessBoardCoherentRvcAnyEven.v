(** * Coherent board RVC fetch at every halfword-aligned PC *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus BareFetch RamChunks FenceEquiv JumpAlignment
  ScalarAccessBoardTranslationProfile ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan ScalarAccessDirectTranslationCache ICacheBoundary
  ScalarAccessBoardCoherentRvcChoice.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_board_rvc_choice_result ram_size hid h s rom ram pa tlb' walk lo : Prop :=
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let ic := hart_icache h in
  let txns := walk ++ [ram_read_txn ram RFetch (pa, W2)] in
  (fetch_instr_direct cfg h walk
     (FetchOk 2 (BitOps.zext32 lo) (decode16 lo) tlb' ic) /\
   bus_txns_step (ram_bus_step base size) walk ram ram /\
   icache_byte_matches_ram ram ic /\
   exists fetched trace,
     sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
       (s, mem) (ST.F_RVC lo) (fetched, mem) trace /\
     R_hart (set_tlb h tlb') fetched /\
     R_scalar_direct_translation_cache tlb' fetched /\
     forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s) \/
  (fetch_instr_direct cfg h txns
     (FetchOk 2 (BitOps.zext32 lo) (decode16 lo) tlb' (icache_insert_half ic pa lo)) /\
   bus_txns_step (ram_bus_step base size) txns ram ram /\
   icache_byte_matches_ram ram (icache_insert_half ic pa lo) /\
   exists fetched trace,
     sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
       (s, mem) (ST.F_RVC lo) (fetched, mem) trace /\
     R_hart (set_tlb h tlb') fetched /\
     R_scalar_direct_translation_cache tlb' fetched /\
     forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).

Local Lemma scalar_pc_half_aligned_rem4_cases pc :
  is_aligned pc W2 = true ->
  Z.rem (bv_unsigned pc) 4 = 0 \/ Z.rem (bv_unsigned pc) 4 = 2.
Proof.
  intro Halign. unfold is_aligned in Halign.
  apply bool_decide_eq_true_1 in Halign. simpl in Halign.
  change (bv_unsigned pc mod 2 = 0) in Halign.
  assert (Hnonneg : 0 <= bv_unsigned pc) by apply bv_unsigned_in_range.
  assert (Hmod2 : bv_unsigned pc mod 2 = 0).
  { exact Halign. }
  assert (Hdecomp4 : bv_unsigned pc = 4 * (bv_unsigned pc / 4) + bv_unsigned pc mod 4).
  { pose proof (Z.div_mod (bv_unsigned pc) 4 ltac:(lia)) as Hd4. lia. }
  assert (Hdecomp2 : bv_unsigned pc = 2 * (bv_unsigned pc / 2)).
  { pose proof (Z.div_mod (bv_unsigned pc) 2 ltac:(lia)) as Hd2.
    rewrite Hmod2 in Hd2. lia. }
  assert (Hbound : 0 <= bv_unsigned pc mod 4 < 4) by
    (apply Z.mod_pos_bound; lia).
  assert (Hcases : bv_unsigned pc mod 4 = 0 \/ bv_unsigned pc mod 4 = 2) by nia.
  destruct Hcases as [H0|H2]; [left|right];
    rewrite Z.rem_mod_nonneg by lia; assumption.
Qed.

Theorem scalar_sail_board_coherent_rvc_fetch_any_even ram_size hid h s rom ram pa tlb' walk lo :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let ic := hart_icache h in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned pc W2 = true ->
  sail_misa_c_enabled s ->
  is_compressed lo = true ->
  lo = ram_half ram pa ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) walk ram ram ->
  ((Z.rem (bv_unsigned pc) 4 = 0 ->
      range_contains base size pa W4 = true /\
      pmp_check (csr_pmp cs) priv pa W4 AccFetch = true) /\
   (Z.rem (bv_unsigned pc) 4 = 2 ->
      range_contains base size pa W2 = true /\
      pmp_check (csr_pmp cs) priv pa W2 AccFetch = true)) ->
  icache_byte_matches_ram ram ic ->
  scalar_board_rvc_choice_result ram_size hid h s rom ram pa tlb' walk lo.
Proof.
  intros board cfg pc cs priv base size ic Hsize Hrel Hcache Hpaging Hsatp
    Hcontrols Hlegal Hhalf Hc Hcomp Hlo Htranslate Hwalk Hpolicy Hcoherent.
  destruct (scalar_pc_half_aligned_rem4_cases pc Hhalf) as [Hrem4|Hrem4].
  - destruct (proj1 Hpolicy Hrem4) as [Hrange Hpmp].
    unfold scalar_board_rvc_choice_result.
    eapply scalar_sail_board_aligned_coherent_rvc_fetch_choice;
      try eassumption; try reflexivity.
  - destruct (proj2 Hpolicy Hrem4) as [Hrange Hpmp].
    unfold scalar_board_rvc_choice_result.
    eapply scalar_sail_board_coherent_rvc_fetch_choice;
      try eassumption; try reflexivity.
Qed.
