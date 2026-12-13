(** * A high-half translation fault retains the first half's direct TLB *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessFetchExceptionContext ScalarAccessOrdinaryTrapHandler SailBridge SailRun HartStateEquiv MachineRegisterEquiv PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge BareFetch RamChunks FenceEquiv
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessBoardSourceFaultDenial ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardHalfFetchFromSource ScalarAccessHalfwordFetch ScalarAccessBoardLowFetchFault
  BoundaryOutcomeAgreement ScalarAccessGeometry ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan Sv39EquivWalkBody JumpAlignment RvcFetchPhysical2 RvcFetchBaseHalfwordPC.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_high_fetch_translation_fault ram_size hid h s rom ram
    pa tlb1 low_walk high_walk exc :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let lo := ram_half ram pa in
  let txns := (low_walk ++ [ram_read_txn ram RFetch (pa, W2)]) ++ high_walk in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pte_pma_denial_reflects_to_sail cfg ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  is_compressed lo = false ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc low_walk (TransOk pa tlb1) ->
  translate_addr_direct cfg cs tlb1 priv AccFetch hi high_walk (TransFault exc) ->
  bus_txns_step (ram_bus_step base size) low_walk ram ram ->
  bus_txns_step (ram_bus_step base size) high_walk ram ram ->
  range_contains base size pa W2 = true ->
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
  fetch_instr_direct cfg h txns (FetchFault exc hi tlb1) /\
  bus_txns_step (ram_bus_step base size) txns ram ram /\
  exists fetched trace context,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_Error context) (fetched, mem) trace /\
    sail_exception_outcome context = HTrap false (exception_code exc) hi /\
    R_hart (set_tlb h tlb1) fetched /\
    R_scalar_direct_translation_cache tlb1 fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s) /\
    (exists exception, scalar_address_exception exc exception /\
      context = scalar_address_exception_context exception hi).
Proof.
  intros board cfg pc hi cs priv base size mem lo txns Hsize Hrel Hcache Hpaging Hsatp
    Hcontrols Hlegal Hreflect Hrem HC Hbase Hlow Hhigh Hlow_bus Hhigh_bus Hrange Hpmp.
  destruct (RvcFetchPhysical2.mod4_two_low_bits pc Hrem) as (Hrem2 & _).
  assert (Halign : is_aligned pc W2 = true).
  { unfold is_aligned. apply bool_decide_true.
    change (bv_unsigned pc mod 2 = 0).
    rewrite <- Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pc); lia).
    exact Hrem2. }
  destruct (scalar_sail_board_half_fetch_from_source ram_size hid h s rom ram
    (hart_icache h) pc pa tlb1 low_walk Hsize Hrel Hcache Hpaging Hsatp Hcontrols
    Hlegal Halign Hlow Hlow_bus Hrange Hpmp)
    as (Hsource_low & Hbus & fetched & t_low & Hfetch_low & Hfetched & Hcache1 & Hframe).
  split.
  { unfold txns. eapply Fetch_HiFault; [|exact Hsource_low|exact Hbase|].
    - unfold bv_bit. change (Z.testbit (bv_unsigned pc) 0 = false).
      rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 1 0) by lia.
      change (2 ^ 1) with 2.
      rewrite <- Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pc); lia).
      now rewrite Hrem2.
    - now apply FetchHalf_TransFault. }
  split; [eapply bus_txns_step_append; eassumption|].
  assert (Hcontrols1 : scalar_board_sv39_controls fetched).
  { destruct Hcontrols. constructor; rewrite Hframe by discriminate; assumption. }
  destruct (scalar_sail_board_source_translation_fault ram_size hid
    (set_tlb h tlb1) fetched rom ram AccFetch hi high_walk exc Hsize Hfetched Hcache1
    Hpaging Hsatp Hcontrols1 Hlegal Sv39PermFetch Hreflect Hhigh Hhigh_bus)
    as (t_high_translation & context & fault & Htranslate & _ & Hcause & Hva & _ & Hfault & Hshape).
  assert (Hpriv : ST.register_lookup sail_priv_reg fetched = pmp_sail_priv priv).
  { rewrite (R_hart_privilege _ _ Hfetched).
    change (sail_privilege_of (hart_priv h) = pmp_sail_priv (hart_priv h)).
    destruct (hart_priv h); reflexivity. }
  destruct (sail_scalar_fetch_bytes_translation_fault board mem pc hi 2 fetched context
    t_high_translation ltac:(rewrite Hpriv; exact Htranslate)) as (t_high & Hfetch_high).
  assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
  assert (Hpc_fetched : ST.register_lookup sail_pc_reg fetched = pc)
    by exact (eq_sym (R_hart_pc _ _ Hfetched)).
  assert (Hword : bv_extract 0 2 lo = Z_to_bv 2 3)
    by now apply RvcFetchBaseHalfwordPC.ram_half_not_compressed_low2.
  destruct (sail_scalar_fetch_halfword_base board mem s fetched fetched lo
    (ST.FetchBytes_Exception (width := 2) context) t_low t_high
    ltac:(now rewrite Hpc) HC Hword ltac:(now rewrite Hpc)
    ltac:(now rewrite Hpc) ltac:(now rewrite Hpc, sail_scalar_address_offset))
    as (trace & Hfetch).
  exists fetched, trace, context. split; [exact Hfetch|]. split.
  - rewrite <- Hfault in Hcause |- *. now apply scalar_fetch_fault_context_outcome.
  - split; [exact Hfetched|]. split; [exact Hcache1|]. split; [exact Hframe|].
    rewrite <- Hfault in Hcause |- *. exact (scalar_sv39_fetch_context_kind fault context hi Hshape Hcause).
Qed.
