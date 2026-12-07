(** * Exact-PMA fetch after the actual board sample *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge
  IrqEquivTimerProfile IrqEquivUpdateFull SailPostlude JumpAlignment SailBoardInputs
  ScalarAccessUpdateMip MacroSchedule RamChunks ICacheBoundary
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessDirectTranslationCache ScalarAccessSourceRamTrace
  ScalarAccessSourceTranslationTotal ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardSourceFetchTotal ScalarAccessSourceFetchReadPrefix
  ScalarAccessSourceFetchObservationDeterminism
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Local Lemma scalar_exact_board_fetch_walk_success cs tlb priv va ram walk result :
  translate_addr_direct cfg cs tlb priv AccFetch va walk result ->
  bus_txns_step bus walk ram ram ->
  Forall scalar_ram_load_store_success walk.
Proof.
  intros Hwalk Hbus.
  destruct (scalar_sail_board_direct_translation_total 0x80000000 0 cs tlb priv AccFetch va ram
    ltac:(lia)) as (expected & result' & Hexpected & Hram & Hall).
  destruct (scalar_source_direct_translation_ram_deterministic
    (vb_ram_base board) (vb_ram_size board) ram cfg cs tlb priv AccFetch va walk result
    expected result' Hwalk Hexpected Hbus Hram) as [-> _].
  exact Hall.
Qed.

Local Lemma scalar_exact_board_half_fetch_trace_success cs tlb ic priv va ram txns result :
  fetch_half_using translate_addr_direct cfg cs tlb ic priv va txns result ->
  bus_txns_step bus txns ram ram ->
  Forall scalar_ram_load_store_success txns.
Proof.
  intros Hhalf Hbus.
  destruct Hhalf as [walk exc Hwalk | walk pa tlb' Hwalk Hdeny |
    walk pa tlb' half Hwalk Hpmp Hpma Hhit |
    walk pa tlb' value Hwalk Hpmp Hpma |
    walk pa tlb' Hwalk Hpmp Hpma];
    try solve [eapply scalar_exact_board_fetch_walk_success; eassumption].
  - destruct (scalar_ram_read_prefix _ _ walk _ ram ram
      (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Hwalk) Hbus)
      as [Hprefix _].
    apply Forall_app. split.
    + eapply scalar_exact_board_fetch_walk_success; eassumption.
    + constructor; [split; [exact I|eexists; reflexivity]|constructor].
  - destruct (scalar_ram_read_prefix _ _ walk _ ram ram
      (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Hwalk) Hbus)
      as [_ Hlast].
    pose proof (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
      0x80000000 0 pa W2 ltac:(lia)) Hpma) as Hrange.
    destruct (scalar_ram_load_trace_head (vb_ram_base board) (vb_ram_size board)
      pa W2 RFetch ram BusFault [] ram Hlast) as [Hreply _].
    change (range_contains (vb_ram_base board) (vb_ram_size board) pa W2 = true) in Hrange.
    rewrite Hrange in Hreply. discriminate.
Qed.

Theorem scalar_exact_board_fetch_trace_success h ram txns result :
  fetch_instr_direct cfg h txns result ->
  bus_txns_step bus txns ram ram ->
  Forall scalar_ram_load_store_success txns.
Proof.
  intros Hfetch Hbus.
  destruct Hfetch; try solve [constructor];
    try solve [eapply scalar_exact_board_half_fetch_trace_success; eassumption].
  all: match goal with
    | Hhalf : fetch_half_using _ _ _ _ _ _ _ ?start ?res,
      Hram : bus_txns_step _ (?start ++ ?rest) _ _ |- _ =>
        pose proof (ScalarAccessSourceFetchObservationDeterminism.scalar_source_half_fetch_only_loads
          _ _ _ _ _ _ _ _ Hhalf) as Hloads;
        destruct (scalar_ram_read_prefix _ _ start rest ram ram Hloads Hram) as [Hleft Hright];
        apply Forall_app; split; eapply scalar_exact_board_half_fetch_trace_success; eassumption
    end.
Qed.

Theorem scalar_exact_board_sampled_fetch_total sys h s :
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  is_aligned (hart_pc h) W2 = true ->
  exists txns source result final_tlb fetched trace,
    Forall scalar_ram_load_store_success txns /\
    scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys)
      txns source result final_tlb fetched trace.
Proof.
  intros sampled Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned.
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s 0 false Hboundary)
    as (_ & _ & _ & Hrel & Hcache & Hcontrols & _ & Hmisa).
  assert (HC : sail_misa_c_enabled sampled).
  { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa sampled) = Z_to_bv 1 1).
    fold sampled in Hmisa. rewrite Hmisa. apply bv_eq. vm_compute. reflexivity. }
  destruct (scalar_exact_board_even_fetch_total h sampled (sys_rom sys) (sys_ram sys)
    Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Hcoherent Haligned HC)
    as (txns & source & result & final_tlb & fetched & trace & Hmatch).
  exists txns, source, result, final_tlb, fetched, trace. split; [|exact Hmatch].
  destruct Hmatch as (Hsource & Hbus & _).
  exact (scalar_exact_board_fetch_trace_success h (sys_ram sys) txns source Hsource Hbus).
Qed.

Corollary scalar_exact_board_sampled_fetch_matches_source sys h s source_txns source before_end :
  let ram := sys_ram sys in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  is_aligned (hart_pc h) W2 = true ->
  fetch_instr_direct cfg h source_txns source ->
  bus_txns_step bus source_txns ram before_end ->
  before_end = ram /\
  exists txns paired result final_tlb fetched trace,
    scalar_source_fetch_observation source = scalar_source_fetch_observation paired /\
    Forall scalar_ram_load_store_success txns /\
    scalar_exact_board_fetch_match h sampled (sys_rom sys) ram
      txns paired result final_tlb fetched trace.
Proof.
  intros ram sampled Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hsource Hbus.
  split.
  { exact (scalar_source_fetch_ram_preserved cfg h (vb_ram_base board) (vb_ram_size board)
      source_txns source ram before_end Hsource Hbus). }
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hlegal Hcoherent Haligned)
    as (txns & paired & result & tlb & fetched & trace & Hall & Hmatch).
  exists txns, paired, result, tlb, fetched, trace. split; [|now split].
  pose proof Hmatch as (Hpaired & Hpaired_bus & _).
  eapply (scalar_source_coherent_fetch_observation_deterministic
    cfg h (vb_ram_base board) (vb_ram_size board) ram source_txns txns
    source paired before_end ram); try eassumption.
  intro pa.
  exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range 0x80000000 0 pa W2 ltac:(lia))).
Qed.
