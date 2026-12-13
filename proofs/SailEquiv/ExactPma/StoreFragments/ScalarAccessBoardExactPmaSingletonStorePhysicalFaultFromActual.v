(** * Reflect an actual STORE protection fault over one virtual range *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv PCBridge FenceEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge BoundaryOutcomeAgreement SeqMacroOutcome
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache ScalarAccessPointerMask Sv39EquivPmpScan Sv39EquivWalkBody
  ScalarAccessStoreMacro ScalarAccessExecuteStore ScalarAccessBoardExactPma ScalarMstatusModePreservation
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaSingletonStoreVirtualFaultReflect
  ScalarAccessBoardExactPmaWriteProtectionReflect ScalarAccessBareTranslation ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaObservedSingletonStoreProtectionTrap
  MemComposition ScalarAccessAlignedPmpDenial ScalarAccessAlignedSource ScalarAccessTranslatedAlignment.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_singleton_store_physical_fault_from_actual
    h s rom ram rs1 rs2 (imm : bv 12) w outcome final trace :
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let len := width_bytes w in
  let payload := scalar_store_payload w (read_xreg h rs2) in
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)] ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa (width_bytes_Z w) AccStore false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true) ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w) payload
      (ST.Store ST.Data) false false false)
    (s, mem) (Values.Err outcome) final trace ->
  (exists exc walk,
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransFault exc) /\
    bus_txns_step bus walk ram ram) \/
  (exists pa target tlb' walk body,
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') /\
    store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w
      (word_to_le_bytes w (read_xreg h rs2)) walk (StoreFault ExcStoreAccessFault target [] tlb') /\
    bus_txns_step bus walk ram ram /\
    final = (body, mem) /\
    R_hart (set_tlb h tlb') body /\
    R_scalar_direct_translation_cache tlb' body /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r s) /\
    outcome = Sail.with_excinst_offset
      (ST.Trap (ST.register_lookup sail_priv_reg body,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target, sail_pc body))
      (ST.Virtaddr va)).
Proof.
  intros mem cs priv eff va len payload Hranges Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal Hstatus Hpmm Hroute Hactual.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hlen : (1 <= len <= 8)%nat) by (destruct w; cbv [len width_bytes]; lia).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  destruct (scalar_exact_board_singleton_store_virtual_translation_fault_reflects 0x80000000
    h s rom ram rs1 imm w payload outcome
    final trace Hsize Hranges Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hstatus Hpmm Hactual)
    as (error & tinfo & taddr & twrite & tpre & tpaging & tfragment &
      _ & _ & _ & Houter & _ & _ & _ & Hfragment & _ & Hphase).
  destruct Hphase as [(reported & context & exc & walk & t_translate & t_trap &
    Htranslate & _ & Hwalk & _) | (physical & pbmt & translated & t_translate & Htranslated)].
  { left. now exists exc, walk. }
  right.
  destruct (scalar_exact_board_translation_reflects 0x80000000 0 h s rom ram AccStore va
    (Values.Ok (physical, pbmt, tt)) translated t_translate
    Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Sv39PermStore Htranslated)
    as (walk & [pa tlb'|exc] & Hsource & Hwalk & _ & Hresult).
  2: { destruct Hresult as (context & fault & Herror & _). discriminate Herror. }
  destruct Hresult as (Haddress & Hmemory & Hbody & Hbody_cache & Hframe).
  injection Haddress as Haddress Hpbmt. subst physical pbmt.
  destruct translated as [body body_mem]. cbn in Hmemory. subst body_mem.
  pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 s body Hframe Hcontrols)
    as Hbody_controls.
  pose proof (scalar_paging_registers_from_hart (set_tlb h tlb') body eff Hbody Hpaging Hsatp)
    as Hprofile.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff body Hprofile) as (t_paging & Hpaging_run).
  change (sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va)
    (Z.of_nat len) payload (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Err error) final tfragment) in Hfragment.
  destruct Hbody_controls as [Htable Hhtif _ _ _].
  destruct (scalar_exact_board_translated_write_protection_error_reflects 0x80000000
    cs priv (hart_tlb h) tlb' s body rom ram va pa len ai payload walk t_translate t_paging
    error final tfragment Hsize Hlen Htable Hhtif eq_refl Hgva (R_hart_pmp _ _ Hbody)
    Hlegal (Hroute pa walk tlb' Hsource Hwalk) Hsource Htranslated Hpaging_run Hfragment)
    as (target & Hranged_fault & Herror & Hfinal & Hclassification).
  exists pa, target, tlb', walk, body.
  split; [exact Hsource|].
  split.
  { destruct (is_aligned va w) eqn:Halign.
    - destruct Hclassification as [(Hpma & ->) | (fault & Hdenied & -> & _)].
      + unfold store_scalar_using. rewrite Halign, andb_false_r, split_access_chunks_aligned.
        * apply StoreChunks_Fault. eapply StoreChunk_PmpPmaFault; [exact Hsource|now right].
        * now apply ScalarAccessAlignedSource.scalar_aligned_remainder.
      + pose proof (translate_addr_direct_success_preserves_alignment _ _ _ _ _ _ _ _ _ _
          Hsource Halign) as Hpa.
        destruct (ScalarAccessBoardExactPmaObservedSingletonStoreProtectionTrap.scalar_exact_aligned_store_pmp_denial
          cs eff va pa w fault Hpa Hdenied) as (Hpmp & ->).
        exact (scalar_aligned_store_pmp_denied_source translate_addr_direct cfg cs priv []
          (hart_tlb h) tlb' va pa w (word_to_le_bytes w (read_xreg h rs2)) walk Halign Hsource Hpmp).
    - unfold store_scalar_using. change (cfg_sail_scalar_access cfg) with true.
      rewrite Halign. cbn [negb andb].
      change (scalar_write_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
        (scalar_virtual_ranges (translation_active cs eff) va w)
        (word_to_le_bytes w (read_xreg h rs2)) walk (StoreFault ExcStoreAccessFault target [] tlb')).
      rewrite Hranges, <- (scalar_store_payload_agrees w (read_xreg h rs2)).
      exact Hranged_fault. }
  split; [exact Hwalk|]. split; [exact Hfinal|].
  split; [exact Hbody|]. split; [exact Hbody_cache|]. split; [exact Hframe|].
  exact (eq_trans Houter
    (f_equal (fun value => Sail.with_excinst_offset value (ST.Virtaddr va)) Herror)).
Qed.
