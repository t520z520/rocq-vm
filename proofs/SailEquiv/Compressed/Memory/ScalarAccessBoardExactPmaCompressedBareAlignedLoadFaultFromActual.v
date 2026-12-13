(** * Classify an actual Bare aligned LOAD failure on the exact board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv PCBridge ClockBridge
  Sv39EquivPmpScan Sv39EquivWalkBody ScalarAccessPaging ScalarAccessBareTranslation
  ScalarAccessOrdinaryTrapHandler ScalarAccessAlignedRange ScalarAccessTranslatedAlignment MemComposition
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamRange ScalarAccessVirtualRamLoad
  ScalarAccessBoardExactPmaBareAlignedLoadAddressTrap.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_bare_aligned_load_fault_from_actual
    cs priv tlb s rom ram va w reported final trace :
  let eff := effective_priv cs priv AccLoad in
  let len := width_bytes w in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  is_aligned va w = true ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (pma_check_range cfg va width AccLoad false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) va len = true) ->
  sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Err reported) final trace ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w []
    (LoadFault ExcLoadAccessFault va tlb) /\
  final = (s, mem) /\
  reported = ST.Trap (ST.register_lookup sail_priv_reg s,
    scalar_address_exception_context (ST.E_Load_Access_Fault tt) va, sail_pc s) /\
  (pmp_check (csr_pmp cs) eff va w AccLoad = false \/ pma_check_access cfg va w AccLoad false false = None).
Proof.
  intros eff len width mem ai Halign Hprofile Hbare Htable Hhtif Hpmp Hlegal Hroute Hactual.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  destruct (scalar_bare_direct_translation_agrees board cfg cs tlb priv AccLoad va s mem
    Hprofile Hbare Sv39PermLoad) as (Hsource & _ & t_translate & Htranslate).
  assert (Hdenied : pmp_check (csr_pmp cs) eff va w AccLoad = false \/
    pma_check_access cfg va w AccLoad false false = None).
  { destruct Hroute as [Hpma|Hrange]; [right; exact Hpma|].
    destruct (pmp_check (csr_pmp cs) eff va w AccLoad) eqn:Hallow; [|left; reflexivity].
    assert (Hlen : (1 <= len <= 8)%nat) by (destruct w; cbv [len width_bytes]; lia).
    destruct (scalar_exact_board_ram_range_permissions 0x80000000 s va len false
      Hsize Hlen Hrange Htable) as (Hpma & Hpma_sail & Hnowrap & Hclint & Hsig).
    pose proof (ScalarAccessAlignedRange.scalar_aligned_checks_are_single cs eff AccLoad va
      w pma_ram_attrs Halign) as Hchecks.
    assert (Hchecks_allow :
      scalar_first_denied (scalar_physical_checks cs eff AccLoad va len pma_ram_attrs) = None).
    { change (scalar_first_denied
        (scalar_physical_checks cs eff AccLoad va (width_bytes w) pma_ram_attrs) = None).
      rewrite Hchecks, Hallow. reflexivity. }
    destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (t_paging & Hpaging).
    assert (Hsingleton : scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)]).
    { rewrite Hbare. reflexivity. }
    destruct (scalar_virtual_ram_load_range_agrees board cfg translate_addr_direct cs priv tlb tlb
      s s rom ram va va w ai pma_ram_attrs [] t_paging t_translate eq_refl Hsingleton Hpaging
      Hsource Htranslate Hpma_sail Hpma eq_refl Hpmp Hlegal Hchecks_allow Hrange Hnowrap Hhtif Hclint Hsig)
      as (reads & t_priv & t_read & t_post & _ & _ & Hrun).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hrun) as (Houtcome & _ & _).
    discriminate Houtcome. }
  destruct (scalar_exact_board_bare_aligned_load_address_protection_denied 0x80000000
    cs priv tlb s rom ram va w Hsize Hprofile Hbare Halign Hpmp Hlegal Htable Hdenied)
    as (canonical & Hrun).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hrun) as (Houtcome & Hfinal & _).
  injection Houtcome as Hreported.
  split.
  - unfold load_scalar_using. rewrite Halign, Bool.andb_false_r.
    rewrite split_access_chunks_aligned by
      exact (ScalarAccessTranslatedAlignment.scalar_is_aligned_remainder _ _ Halign).
    apply LoadChunks_Fault. eapply LoadChunk_PmpPmaFault; eassumption.
  - exact (conj Hfinal (conj Hreported Hdenied)).
Qed.
