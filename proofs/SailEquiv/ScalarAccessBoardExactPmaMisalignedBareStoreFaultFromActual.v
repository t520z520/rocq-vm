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
  ScalarAccessDirectTranslationCache ScalarAccessPointerMask Sv39EquivPmpScan
  ScalarAccessStoreMacro ScalarAccessExecuteStore ScalarAccessBoardExactPma ScalarMstatusModePreservation
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaSingletonStoreVirtualFaultReflect
  ScalarAccessBoardExactPmaStoreFragmentErrorReflect
  ScalarAccessBoardExactPmaObservedSplitStorePmpTrap.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma scalar_bare_store_translation_result cs tlb priv va walk outcome :
  translation_active cs (effective_priv cs priv AccStore) = false ->
  translate_addr_direct cfg cs tlb priv AccStore va walk outcome ->
  walk = [] /\ outcome = TransOk va tlb.
Proof.
  intros Hbare Htranslate.
  destruct Htranslate; try solve [split; reflexivity];
  match goal with
  | Hactive : translation_active _ _ = true |- _ =>
    change (translation_active cs (effective_priv cs priv AccStore) = true) in Hactive;
    congruence
  end.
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
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hlen : (1 <= len <= 8)%nat) by (destruct w; cbv [len width_bytes]; lia).
  assert (Hranges : scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)])
    by (rewrite Hbare; reflexivity).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  destruct (scalar_exact_board_singleton_store_virtual_translation_fault_reflects 0x80000000
    h s rom ram rs1 imm w payload (ST.Trap (fault_priv, reported, fault_pc))
    final trace Hsize Hranges Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hstatus Hpmm Hactual)
    as (error & tinfo & taddr & twrite & tpre & tpaging & tfragment &
      _ & _ & _ & Houter & _ & _ & _ & Hfragment & _ & _).
  change (sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va)
    (Z.of_nat len) payload (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Err error) final tfragment) in Hfragment.
  assert (Hphysical : forall pa walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true).
  { intros pa walk tlb' Htranslate _.
    destruct (scalar_bare_store_translation_result cs (hart_tlb h) priv va walk _ Hbare Htranslate)
      as (_ & Hresult).
    injection Hresult as Haddress Htlb. subst pa. exact Hroute. }
  destruct (scalar_exact_board_store_fragment_error_reflects 0x80000000 h s rom ram va len
    ai payload error final tfragment Hsize Hlen Hhart Hcache Hpaging Hsatp Hcontrols Hlegal
    eq_refl Hgva Hphysical Hfragment)
    as (walk & exc & target & tlb' & translated & context & ttranslate &
      _ & Hstore & _ & Hfinal & Hrelated & Hcache' & Herror & Hlabel &
      [(Htranslate & _) | (pa & -> & Htranslate & _)]).
  - destruct (scalar_bare_store_translation_result cs (hart_tlb h) priv va walk _ Hbare Htranslate)
      as (_ & Hbad). discriminate.
  - destruct (scalar_bare_store_translation_result cs (hart_tlb h) priv va walk _ Hbare Htranslate)
      as (-> & Hresult).
    injection Hresult as Haddress Htlb. subst tlb'.
    replace (set_tlb h (hart_tlb h)) with h in Hrelated by (destruct h; reflexivity).
    exists target, translated.
    split.
    { unfold store_scalar_using. change (cfg_sail_scalar_access cfg) with true.
      rewrite Hmisaligned. cbn [negb andb].
      change (scalar_write_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
        (scalar_virtual_ranges (translation_active cs eff) va w)
        (word_to_le_bytes w (read_xreg h rs2)) [] (StoreFault ExcStoreAccessFault target [] (hart_tlb h))).
      rewrite Hranges, <- (scalar_store_payload_agrees w (read_xreg h rs2)).
      exact Hstore. }
    split.
    { rewrite <- Hlabel.
      exact (ScalarAccessBoardExactPmaObservedSplitStorePmpTrap.scalar_split_store_classified_reported_label
        _ _ _ _ _ _ _ _ Houter Herror). }
    exact (conj Hfinal (conj Hrelated Hcache')).
Qed.
