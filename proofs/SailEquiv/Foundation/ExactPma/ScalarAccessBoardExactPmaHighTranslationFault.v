(** * A high-half translation fault with an exact-table coherent low fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv ClockBridge
  SailPhysicalBus SailScalarPhysicalBus PCBridge BareFetch RamChunks FenceEquiv JumpAlignment ICacheBoundary
  ScalarAccessBoardExactPmaHalfFetch ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardCoherentAlignedFetch
  ScalarAccessBoardSplitFetch ScalarAccessHalfwordFetch ScalarAccessBoardLowFetchFault
  ScalarAccessFetchExceptionContext ScalarAccessOrdinaryTrapHandler BoundaryOutcomeAgreement
  ScalarAccessGeometry ScalarAccessDirectTranslationCache ScalarAccessSourceTranslationDeterminism
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan Sv39EquivWalkBody
  Sv39EquivWalkRun RvcFetchBaseHalfwordPC.

Import Sv39EquivWalkRun.
Open Scope Z_scope.

Theorem scalar_exact_board_high_fetch_translation_fault ram_size h s low_regs rom ram
    pa tlb1 low_walk high_walk hit exc ttranslate :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let lo := ram_half ram pa in
  let txns := scalar_coherent_half_trace ram pa low_walk hit ++ high_walk in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_hart (set_tlb h tlb1) low_regs ->
  R_scalar_direct_translation_cache tlb1 low_regs ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r low_regs = ST.register_lookup r s) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls ram_size s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  is_compressed lo = false ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc low_walk (TransOk pa tlb1) ->
  translate_addr_direct cfg cs tlb1 priv AccFetch hi high_walk (TransFault exc) ->
  bus_txns_step (ram_bus_step base size) low_walk ram ram ->
  bus_txns_step (ram_bus_step base size) high_walk ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (low_regs, mem) ttranslate ->
  range_contains base size pa W2 = true ->
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
  icache_byte_matches_ram ram (hart_icache h) ->
  (hit = true -> exists halfword, icache_lookup_half (hart_icache h) pa = Some halfword) ->
  fetch_instr_direct cfg h txns (FetchFault exc hi tlb1) /\
  bus_txns_step (ram_bus_step base size) txns ram ram /\
  exists trace context high_translation_trace,
    sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Error context) (low_regs, mem) trace /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr hi) (ST.InstructionFetch tt) (pmp_sail_priv priv))
      (low_regs, mem) (Values.Err (context, tt)) (low_regs, mem) high_translation_trace /\
    ptw_read_txns base size high_translation_trace = high_walk /\
    sail_exception_outcome context = HTrap false (exception_code exc) hi /\
    R_hart (set_tlb h tlb1) low_regs /\
    R_scalar_direct_translation_cache tlb1 low_regs /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r low_regs = ST.register_lookup r s) /\
    (exists exception, scalar_address_exception exc exception /\
      context = scalar_address_exception_context exception hi).
Proof.
  intros board cfg pc hi cs priv base size mem handle lo txns Hsize Hrel Hrel1 Hcache1 Hframe
    Hpaging Hsatp Hcontrols Hlegal Hrem HC Hbase Hlow Hhigh Hlow_bus Hhigh_bus Htranslate
    Hrange Hpmp Hcoherent Hhit.
  destruct (ScalarAccessBoardSplitFetch.scalar_split_fetch_half_alignment pc Hrem)
    as (Hbit & Halign & _).
  pose proof (scalar_exact_board_sv39_controls_after_translation ram_size s low_regs Hframe Hcontrols)
    as Hcontrols1.
  destruct (scalar_exact_board_coherent_half_fetch ram_size h s low_regs rom ram pc pc (hart_icache h)
    pa tlb1 low_walk hit ttranslate Hsize Hrel Hrel1 Hcache1 Hframe
    (scalar_exact_board_sv39_pma _ _ Hcontrols1) (scalar_exact_board_sv39_htif _ _ Hcontrols1)
    Hlegal Halign Hlow Hlow_bus Htranslate Hrange Hpmp Hcoherent Hhit)
    as (Hsource_low & Hbus & _ & t_low & Hfetch_low & _ & _ & _).
  split.
  { unfold txns. eapply Fetch_HiFault; [exact Hbit|exact Hsource_low|exact Hbase|].
    now apply FetchHalf_TransFault. }
  split; [eapply bus_txns_step_append; eassumption|].
  destruct Hcontrols1 as [Hpma Hhtif Hukte Hsse Hpbmt].
  destruct (scalar_exact_board_translation_total ram_size 0 (set_tlb h tlb1) low_regs rom ram AccFetch hi
    Hsize Hrel1 Hcache1 Hpaging Hsatp Hlegal Sv39PermFetch Hpma Hhtif Hukte Hsse Hpbmt)
    as (other_walk & other_result & Hother & Hother_bus & Hpaired).
  destruct (scalar_source_direct_translation_ram_deterministic base size ram cfg cs tlb1 priv AccFetch hi
    other_walk other_result high_walk (TransFault exc) Hother Hhigh Hother_bus Hhigh_bus)
    as (Hwalk_eq & Hresult_eq).
  subst other_walk other_result.
  destruct Hpaired as (t_high_translation & context & fault & Hhigh_translate & Hhigh_ptw &
    Hcause & Hva & _ & Hfault & Hshape).
  assert (Hpriv : ST.register_lookup sail_priv_reg low_regs = pmp_sail_priv priv)
    by exact (R_hart_privilege _ _ Hrel1).
  destruct (sail_scalar_fetch_bytes_translation_fault board mem pc hi 2 low_regs context
    t_high_translation ltac:(now rewrite Hpriv)) as (t_high & Hfetch_high).
  assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
  assert (Hpc_fetched : ST.register_lookup sail_pc_reg low_regs = pc)
    by exact (eq_sym (R_hart_pc _ _ Hrel1)).
  assert (Hword : bv_extract 0 2 lo = Z_to_bv 2 3)
    by now apply RvcFetchBaseHalfwordPC.ram_half_not_compressed_low2.
  destruct (sail_scalar_fetch_halfword_base board mem s low_regs low_regs lo
    (ST.FetchBytes_Exception (width := 2) context) t_low t_high
    ltac:(now rewrite Hpc) HC Hword ltac:(now rewrite Hpc)
    ltac:(now rewrite Hpc) ltac:(now rewrite Hpc, sail_scalar_address_offset))
    as (trace & Hfetch).
  exists trace, context, t_high_translation. split; [exact Hfetch|].
  split; [exact Hhigh_translate|]. split; [exact Hhigh_ptw|]. split.
  - rewrite <- Hfault in Hcause |- *. now apply scalar_fetch_fault_context_outcome.
  - split; [exact Hrel1|]. split; [exact Hcache1|]. split; [exact Hframe|].
    rewrite <- Hfault in Hcause |- *. exact (scalar_sv39_fetch_context_kind fault context hi Hshape Hcause).
Qed.
