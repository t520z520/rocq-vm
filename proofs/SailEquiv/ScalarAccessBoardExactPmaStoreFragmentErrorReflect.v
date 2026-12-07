(** * Reflect the source fault of an actual generated STORE fragment *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv ClockBridge PCBridge
  BoundaryOutcomeAgreement SeqMacroOutcome ScalarAccessOrdinaryTrapHandler FenceEquiv
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaStoreTranslationFaultReflect ScalarAccessBoardExactPmaWriteProtectionReflect.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_store_fragment_error_reflects
    ram_size h s rom ram (va : vaddr) (len : nat) ai
    (data : mword (8 * Z.of_nat len)) outcome final trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let bus := ram_bus_step base size in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory rom ram in
  let bytes := bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned data) in
  0 < ram_size <= 0x80000000 ->
  (1 <= len <= 8)%nat ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls ram_size s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = None \/
    sail_physical_byte_range base size pa len = true) ->
  sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) (Z.of_nat len) data (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Err outcome) final trace ->

  exists walk exc target tlb' translated context t_translate,
    Sv39EquivWalkRun.ptw_read_txns base size t_translate = walk /\
    scalar_write_ranges translate_addr_direct cfg cs priv [] (hart_tlb h) [(va, len)] bytes walk
      (StoreFault exc target [] tlb') /\
    bus_txns_step bus walk ram ram /\
    final = (translated, mem) /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    outcome = ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated) /\
    sail_exception_outcome context = HTrap false (exception_code exc) target /\
    ((translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransFault exc) /\
      tlb' = hart_tlb h /\ translated = s) \/
     exists pa,
       exc = ExcStoreAccessFault /\
       translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') /\
       sail_run handle
         (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
         (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) t_translate /\
       (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r s) /\
       ((pma_check_range cfg pa (Z.of_nat len) AccStore false false = None /\ target = va) \/
        exists fault,
          scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = Some fault /\
          target = scalar_fault_address va pa fault /\
          sail_physical_byte_range base size pa len = true)).
Proof.
  intros board cfg handle base size bus cs priv eff mem bytes Hsize Hlen Hhart Hcache Hpaging
    Hsatp Hcontrols Hlegal Hinfo Hgva Hroute Hactual.
  destruct (scalar_exact_board_translated_store_error_reflects_translation ram_size h s rom ram
    va len ai data outcome final trace Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo Hactual)
    as [(context & exc & walk & t_translate & t_trap & _ & _ & _ & Hfinal & Htrap & Hlabel
        & Htranslation & Hbus & Hprojection & Hfault)
      | (physical & pbmt & translated & t_translate & Htranslated)].
  - assert (Hsame : set_tlb h (hart_tlb h) = h) by (destruct h; reflexivity).
    exists walk, exc, va, (hart_tlb h), s, context, t_translate.
    rewrite Hsame.
    split; [exact Hprojection|]. split; [exact (Hfault [] [] bytes)|].
    split; [exact Hbus|]. split; [exact Hfinal|]. split; [exact Hhart|].
    split; [exact Hcache|]. split; [exact Htrap|]. split; [exact Hlabel|].
    left. exact (conj Htranslation (conj eq_refl eq_refl)).
  - destruct physical as [pa].
    rewrite Hinfo in Htranslated.
    destruct (scalar_exact_board_translation_reflects ram_size 0 h s rom ram AccStore va
      (Values.Ok (ST.Physaddr pa, pbmt, tt)) translated t_translate
      Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Sv39PermStore Htranslated)
      as (walk & [source_pa tlb'|exc] & Hsource & Hbus & Hprojection & Hresult).
    2: { destruct Hresult as (context & fault & Herror & _). discriminate Herror. }
    destruct Hresult as (Haddress & Hmemory & Hrelated & Hcache' & Hframe).
    inversion Haddress; subst source_pa pbmt.
    destruct translated as [regs ram_state]. cbn in Hmemory. subst ram_state.
    pose proof (scalar_exact_board_sv39_controls_after_translation ram_size s regs Hframe Hcontrols)
      as [Htable Hhtif _ _ _].
    pose proof (scalar_paging_registers_from_hart (set_tlb h tlb') regs eff Hrelated Hpaging Hsatp)
      as Hprofile.
    destruct (sail_scalar_is_vmem_active_board board mem cs eff regs Hprofile)
      as (paging_trace & Hpaging_run).
    rewrite <- Hinfo in Hpaging_run.
    destruct (scalar_exact_board_translated_write_protection_error_reflects ram_size cs priv
      (hart_tlb h) tlb' s regs rom ram va pa len ai data walk t_translate paging_trace outcome final trace
      Hsize Hlen Htable Hhtif Hinfo Hgva (R_hart_pmp _ _ Hrelated) Hlegal
      (Hroute pa walk tlb' Hsource Hbus) Hsource Htranslated Hpaging_run Hactual)
      as (target & Hfault & Htrap & Hfinal & Hclassification).
    set (context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target).
    pose proof (scalar_address_exception_outcome _ _ target ScalarAccessStore) as Hlabel.
    exists walk, ExcStoreAccessFault, target, tlb', regs, context, t_translate.
    split; [exact Hprojection|]. split; [exact Hfault|]. split; [exact Hbus|].
    split; [exact Hfinal|]. split; [exact Hrelated|]. split; [exact Hcache'|].
    split; [exact Htrap|]. split; [exact Hlabel|].
    right. exists pa. exact (conj eq_refl (conj Hsource (conj Htranslated (conj Hframe Hclassification)))).
Qed.
