(** * Low-half instruction PMA fault under the exact runtime board table *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge FenceEquiv PmpEquiv
  BoundaryOutcomeAgreement JumpAlignment
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaFetch
  ScalarAccessDirectTranslationCache ScalarAccessBoardSourceFetchTotal
  ScalarAccessSourceTranslation ScalarAccessBoardSplitFetch
  ScalarAccessBoardLowFetchProtection ScalarAccessBoardLowFetchFault
  ScalarAccessFetchProtectionFault ScalarAccessFetchExceptionContext ScalarAccessOrdinaryTrapHandler Sv39EquivPmpScan Sv39EquivWalkBody.

Open Scope Z_scope.

Theorem scalar_exact_board_low_fetch_pma_fault ram_size h s fetched rom ram
    pa tlb' walk ttranslate :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let context := Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_hart (set_tlb h tlb') fetched ->
  R_scalar_direct_translation_cache tlb' fetched ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (Z.rem (bv_unsigned pc) 4 = 0 \/ Z.rem (bv_unsigned pc) 4 = 2) ->
  sail_misa_c_enabled s ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt)
    (pmp_sail_priv priv)) (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt))
    (fetched, mem) ttranslate ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) fetched =
    scalar_exact_board_pma_regions ram_size ->
  pma_check_access cfg pa W2 AccFetch false false = None ->
  fetch_instr_direct cfg h walk (FetchFault ExcInstrAccessFault pc tlb') /\
  exists trace,
    sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Error context) (fetched, mem) trace /\
    sail_exception_outcome context = HTrap false (exception_code ExcInstrAccessFault) pc /\
    R_hart (set_tlb h tlb') fetched /\
    R_scalar_direct_translation_cache tlb' fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv mem handle context Hsize Hrel Hhart Hcache Hframe
    Hlegal [Hrem | Hrem] HC Hsource Htranslate Htable Hdenial.
  - assert (Hword : pma_check_access cfg pa W4 AccFetch false false = None).
    { destruct (pma_check_access cfg pa W4 AccFetch false false) as [attrs|] eqn:Hallow;
        [exfalso|reflexivity].
      assert (Hsome : pma_check_access cfg pa W4 AccFetch false false <> None) by congruence.
      pose proof (proj1 (scalar_sail_board_fetch_pma_allows_iff_range ram_size 0 pa W4 Hsize)
        Hsome) as Hrange.
      assert (Hhalf : range_contains (vb_ram_base board) (vb_ram_size board) pa W2 = true).
      { unfold range_contains in Hrange |- *. apply bool_decide_true.
        apply bool_decide_eq_true_1 in Hrange as [Hbase Hlimit].
        split; [exact Hbase|].
        change (bv_unsigned pa + 4 <= 0x80000000 + ram_size) in Hlimit.
        change (bv_unsigned pa + 2 <= 0x80000000 + ram_size). lia. }
      exact (proj2 (scalar_sail_board_fetch_pma_allows_iff_range ram_size 0 pa W2 Hsize)
        Hhalf Hdenial). }
    pose proof (R_hart_frame_tlb _ _ _ Hrel Hframe) as Hfetched_base.
    pose proof (proj1 (scalar_exact_board_fetch_pma_denial_iff ram_size fetched pa W4 Hsize Htable)
      Hword) as Hsail_denial.
    destruct (scalar_fetch_aligned_early_pma_fault board cfg h s fetched rom ram pa tlb' walk
      ttranslate Hrel Hfetched_base Hlegal Hrem Hsource Htranslate (or_intror Hdenial)
      Hsail_denial) as (Hfetch & trace & Hrun & Hcause).
    split; [exact Hfetch|]. exists trace. exact (conj Hrun (conj Hcause (conj Hhart (conj Hcache Hframe)))).
  - destruct (ScalarAccessBoardSplitFetch.scalar_split_fetch_half_alignment pc Hrem)
      as (Hbit & _ & _).
    split.
    { apply Fetch_LoFault; [exact Hbit|].
      apply FetchHalf_PmpPmaFault with (pa := pa); [exact Hsource|now right]. }
    assert (Hpriv : ST.register_lookup sail_priv_reg s = pmp_sail_priv priv).
    { exact (R_hart_privilege _ _ Hrel). }
    assert (Hpriv' : ST.register_lookup sail_priv_reg fetched = pmp_sail_priv priv)
      by (now rewrite Hframe by discriminate).
    assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
    destruct (sail_exact_board_fetch_bytes_pma_fault ram_size rom ram cs s fetched priv
      pc pc pa W2 ttranslate Hsize Htable Hdenial (R_hart_pmp _ _ Hhart)
      Hlegal Hpriv Hpriv' Htranslate) as [tbytes Hbytes].
    destruct (sail_scalar_fetch_halfword_error_after_translation board mem s fetched context tbytes
      ltac:(now rewrite Hpc) HC ltac:(now rewrite Hpc)) as [trace Hrun].
    exists trace. split; [exact Hrun|]. split; [reflexivity|].
    exact (conj Hhart (conj Hcache Hframe)).
Qed.

(** Once the paired translation has reported the fault, the instruction
    fetch uses the same exception context and emits no instruction read. *)
Theorem scalar_board_fetch_after_low_translation_fault ram_size h s rom ram walk exc
    context ttranslate fault :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let pc := hart_pc h in
  let priv := hart_priv h in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  R_hart h s ->
  (Z.rem (bv_unsigned pc) 4 = 0 \/
    (Z.rem (bv_unsigned pc) 4 = 2 /\ sail_misa_c_enabled s)) ->
  translate_addr_direct cfg (hart_csr h) (hart_tlb h) priv AccFetch pc walk (TransFault exc) ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt)
      (pmp_sail_priv priv)) (s, mem) (Values.Err (context, tt)) (s, mem) ttranslate ->
  Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) = Z_to_bv 6 (exception_code exc) ->
  ST.ExceptionContext_excinfo context = pc ->
  sv39_walk_exception AccFetch fault = exc ->
  (exists exception, context = Sail.make_exception_context exception pc false None) ->
  fetch_instr_direct cfg h walk (FetchFault exc pc (hart_tlb h)) /\
  exists trace,
    sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Error context) (s, mem) trace /\
    sail_exception_outcome context = HTrap false (exception_code exc) pc /\
    (exists exception, scalar_address_exception exc exception /\
      context = scalar_address_exception_context exception pc).
Proof.
  intros board cfg pc priv mem handle Hrel Halign Hsource Htranslate Hcause Hva Hfault Hshape.
  assert (Hbit : bv_bit pc 0 = false).
  { unfold bv_bit. change (Z.testbit (bv_unsigned pc) 0 = false).
    rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 2 0) by lia.
    change (2 ^ 2) with 4.
    rewrite <- Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pc); lia).
    destruct Halign as [-> | [-> _]]; reflexivity. }
  split.
  { apply Fetch_LoFault; [exact Hbit|]. now apply FetchHalf_TransFault. }
  assert (Hpriv : ST.register_lookup sail_priv_reg s = pmp_sail_priv priv)
    by exact (R_hart_privilege _ _ Hrel).
  assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
  assert (Hfetch_run : exists trace,
    sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Error context) (s, mem) trace).
  { destruct Halign as [Hrem | [Hrem Hc]].
    - destruct (sail_scalar_fetch_bytes_translation_fault board mem pc pc 4 s context ttranslate
        ltac:(now rewrite Hpriv)) as (t_bytes & Hbytes).
      exact (sail_scalar_fetch_aligned_error_from_bytes board mem s s context t_bytes
        ltac:(now rewrite Hpc) ltac:(now rewrite Hpc)).
    - destruct (sail_scalar_fetch_bytes_translation_fault board mem pc pc 2 s context ttranslate
        ltac:(now rewrite Hpriv)) as (t_bytes & Hbytes).
      exact (sail_scalar_fetch_halfword_error_from_bytes board mem s context t_bytes
        ltac:(now rewrite Hpc) Hc ltac:(now rewrite Hpc)). }
  destruct Hfetch_run as (trace & Hfetch).
  exists trace. split; [exact Hfetch|].
  rewrite <- Hfault in Hcause |- *. split.
  - now apply scalar_fetch_fault_context_outcome.
  - exact (scalar_sv39_fetch_context_kind fault context pc Hshape Hcause).
Qed.
