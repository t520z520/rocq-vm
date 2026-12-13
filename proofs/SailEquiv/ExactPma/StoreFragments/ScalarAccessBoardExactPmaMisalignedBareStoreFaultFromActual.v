(** * Reflect an actual misaligned Bare STORE fault over one virtual range *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv PCBridge
  SailPhysicalBus SailScalarPhysicalBus ClockBridge BoundaryOutcomeAgreement SeqMacroOutcome
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache ScalarAccessPointerMask Sv39EquivPmpScan Sv39EquivWalkBody
  ScalarAccessStoreMacro ScalarAccessExecuteStore ScalarAccessBoardExactPma ScalarMstatusModePreservation
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaSingletonStoreVirtualFaultReflect
  ScalarAccessBoardExactPmaWriteProtectionReflect ScalarAccessBareTranslation ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaSplitStoreVirtualFaultReflect.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_misaligned_bare_store_fault_context_from_actual
    h s rom ram rs1 rs2 (imm : bv 12) w outcome final trace :
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let len := width_bytes w in
  let payload := scalar_store_payload w (read_xreg h rs2) in
  is_aligned va w = false ->
  translation_active cs eff = false ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  (pma_check_range cfg va (width_bytes_Z w) AccStore false false = None \/
   sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) va len = true) ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w) payload
      (ST.Store ST.Data) false false false)
    (s, mem) (Values.Err outcome) final trace ->
  exists target,
    store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w
      (word_to_le_bytes w (read_xreg h rs2)) [] (StoreFault ExcStoreAccessFault target [] (hart_tlb h)) /\
    final = (s, mem) /\
    outcome =
      Sail.with_excinst_offset
        (ST.Trap (ST.register_lookup sail_priv_reg s,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target, sail_pc s))
        (ST.Virtaddr va).
Proof.
  intros mem cs priv eff va len payload Hmisaligned Hbare Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal Hstatus Hpmm Hroute Hactual.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hlen : (1 <= len <= 8)%nat) by (destruct w; cbv [len width_bytes]; lia).
  assert (Hranges : scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)])
    by (rewrite Hbare; reflexivity).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  destruct (scalar_exact_board_singleton_store_virtual_translation_fault_reflects 0x80000000
    h s rom ram rs1 imm w payload outcome
    final trace Hsize Hranges Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hstatus Hpmm Hactual)
    as (error & tinfo & taddr & twrite & tpre & tpaging & tfragment &
      _ & _ & _ & Houter & _ & _ & Hpage & Hfragment & _ & _).
  change (sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va)
    (Z.of_nat len) payload (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Err error) final tfragment) in Hfragment.
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (scalar_bare_direct_translation_agrees board cfg cs (hart_tlb h) priv AccStore
    va s mem Hprofile Hbare Sv39PermStore)
    as (Hsource & _ & ttranslate & Htranslate).
  destruct Hcontrols as [Htable Hhtif _ _ _].
  destruct (scalar_exact_board_translated_write_protection_error_reflects 0x80000000
    cs priv (hart_tlb h) (hart_tlb h) s s rom ram va va len ai payload [] ttranslate tpaging
    error final tfragment Hsize Hlen Htable Hhtif eq_refl Hgva (R_hart_pmp _ _ Hhart)
    Hlegal Hroute Hsource Htranslate Hpage Hfragment)
    as (target & Hstore & Herror & Hfinal & _).
  exists target.
  split.
  { unfold store_scalar_using. change (cfg_sail_scalar_access cfg) with true.
    rewrite Hmisaligned. cbn [negb andb].
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
      (scalar_virtual_ranges (translation_active cs eff) va w)
      (word_to_le_bytes w (read_xreg h rs2)) [] (StoreFault ExcStoreAccessFault target [] (hart_tlb h))).
    rewrite Hranges, <- (scalar_store_payload_agrees w (read_xreg h rs2)).
    exact Hstore. }
  exact (conj Hfinal (eq_trans Houter
    (f_equal (fun value => Sail.with_excinst_offset value (ST.Virtaddr va)) Herror))).
Qed.

Theorem scalar_exact_board_misaligned_bare_store_fault_from_actual
    h s rom ram rs1 rs2 (imm : bv 12) w fault_priv reported fault_pc final trace :
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let len := width_bytes w in
  let payload := scalar_store_payload w (read_xreg h rs2) in
  is_aligned va w = false ->
  translation_active cs eff = false ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  (pma_check_range cfg va (width_bytes_Z w) AccStore false false = None \/
   sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) va len = true) ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w) payload
      (ST.Store ST.Data) false false false)
    (s, mem) (Values.Err (ST.Trap (fault_priv, reported, fault_pc))) final trace ->
  exists target translated,
    store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w
      (word_to_le_bytes w (read_xreg h rs2)) [] (StoreFault ExcStoreAccessFault target [] (hart_tlb h)) /\
    sail_exception_outcome reported = HTrap false (exception_code ExcStoreAccessFault) target /\
    final = (translated, mem) /\
    R_hart h translated /\
    R_scalar_direct_translation_cache (hart_tlb h) translated.
Proof.
  intros mem cs priv eff va len payload Hmisaligned Hbare Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal Hstatus Hpmm Hroute Hactual.
  destruct (scalar_exact_board_misaligned_bare_store_fault_context_from_actual h s rom ram
    rs1 rs2 imm w (ST.Trap (fault_priv, reported, fault_pc)) final trace Hmisaligned Hbare Hhart Hcache
    Hpaging Hsatp Hcontrols Hlegal Hstatus Hpmm Hroute Hactual)
    as (target & Hstore & Hfinal & Hoffset).
  exists target, s. split; [exact Hstore|]. split.
  - destruct (ScalarAccessBoardExactPmaSplitStoreVirtualFaultReflect.scalar_split_store_reported_trap
      (ST.register_lookup sail_priv_reg s)
      (scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target)
      (sail_pc s) va) as (canonical & Hcanonical & Hlabel).
    assert (Hshape : ST.Trap (fault_priv, reported, fault_pc) =
      ST.Trap (ST.register_lookup sail_priv_reg s, canonical, sail_pc s)).
    { exact (eq_trans Hoffset Hcanonical). }
    assert (Hreported : reported = canonical) by now injection Hshape.
    rewrite Hreported, Hlabel.
    exact (scalar_address_exception_outcome ExcStoreAccessFault (ST.E_SAMO_Access_Fault tt)
      target ScalarAccessStore).
  - exact (conj Hfinal (conj Hhart Hcache)).
Qed.
