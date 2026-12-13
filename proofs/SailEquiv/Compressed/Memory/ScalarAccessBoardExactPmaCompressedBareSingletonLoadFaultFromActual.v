(** * Classify an actual Bare singleton LOAD failure on the exact board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv PCBridge ClockBridge
  Sv39EquivPmpScan Sv39EquivWalkBody ScalarAccessPaging ScalarAccessBareTranslation
  ScalarAccessOrdinaryTrapHandler ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBareLoadErrorReflect
  ScalarAccessBoardExactPmaMisalignedRamLoad.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_bare_misaligned_singleton_load_fault_from_actual
    cs priv tlb s rom ram va w reported final trace :
  let eff := effective_priv cs priv AccLoad in
  let len := width_bytes w in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  is_aligned va w = false ->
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
  exists fault txns,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w txns
      (LoadFault ExcLoadAccessFault fault tlb) /\
    bus_txns_step bus txns ram ram /\
    Forall scalar_ram_load_store_success txns /\
    final = (s, mem) /\
    reported = ST.Trap (ST.register_lookup sail_priv_reg s,
      scalar_address_exception_context (ST.E_Load_Access_Fault tt) fault, sail_pc s) /\
    ((pma_check_range cfg va width AccLoad false false = None /\ fault = va /\ txns = []) \/
     (sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) va len = true /\
       scalar_first_denied (scalar_physical_checks cs eff AccLoad va len pma_ram_attrs) = Some fault)).
Proof.
  intros eff len width mem ai Hmisalign Hprofile Hbare Htable Hhtif Hpmp Hlegal Hroute Hactual.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  destruct Hroute as [Hpma|Hrange].
  - destruct (ScalarAccessBoardExactPmaBareLoadDenial.scalar_exact_board_bare_single_fragment_load_pma_denied
      0x80000000 cs priv tlb s rom ram va w Hsize Hmisalign Hprofile Hbare Htable Hpmp Hlegal Hpma)
      as (canonical & Hsource & Hrun).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hrun) as (Hreported & Hfinal & _).
    injection Hreported as Hreported.
    exists va, []. split; [exact Hsource|]. split; [constructor|]. split; [constructor|].
    exact (conj Hfinal (conj Hreported (or_introl (conj Hpma (conj eq_refl eq_refl))))).
  - destruct (scalar_first_denied (scalar_physical_checks cs eff AccLoad va len pma_ram_attrs))
      as [fault|] eqn:Hdenied.
    + destruct (scalar_exact_board_bare_single_fragment_load_pmp_error_reflects 0x80000000
        cs priv tlb s rom ram va fault w reported final trace Hsize Hmisalign Hprofile Hbare Htable
        Hhtif Hpmp Hlegal Hrange Hdenied Hactual)
        as (txns & prefix_len & canonical & Hsource & Hbus & Hsafe & _ & _ & Hfinal & Hreported & _).
      exists fault, txns.
      exact (conj Hsource (conj Hbus (conj Hsafe (conj Hfinal
        (conj Hreported (or_intror (conj Hrange eq_refl))))))).
    + destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (t_paging & Hpaging).
      destruct (scalar_bare_direct_translation_agrees board cfg cs tlb priv AccLoad va s mem
        Hprofile Hbare Sv39PermLoad) as (Hsource & _ & t_translate & Htranslate).
      assert (Hsingleton : scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)]).
      { rewrite Hbare. reflexivity. }
      destruct (scalar_exact_board_single_fragment_misaligned_ram_load 0x80000000
        cs priv tlb tlb s s rom ram va va w ai [] t_paging t_translate Hsize Hmisalign Hsingleton
        eq_refl Hpaging Hsource ltac:(constructor) Htranslate Htable Hhtif Hpmp Hlegal Hdenied Hrange)
        as (reads & canonical & _ & _ & _ & Hrun).
      destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hrun) as (Houtcome & _ & _).
      discriminate Houtcome.
Qed.
