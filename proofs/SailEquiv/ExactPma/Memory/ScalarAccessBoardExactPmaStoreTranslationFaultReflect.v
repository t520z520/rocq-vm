(** * Reflect an actual STORE translation failure to the served source range fault *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv ClockBridge PCBridge
  BoundaryOutcomeAgreement ScalarAccessSv39PageFault
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessTranslateWrite ScalarAccessTranslateWriteFaultSubruns.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_store_translation_error_reflects
    ram_size h s rom ram (va : vaddr) (len : nat) ai
    (data : mword (8 * Z.of_nat len)) context translated t_translate outcome final trace :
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
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls ram_size s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (s, mem) (Values.Err (context, tt)) translated t_translate ->
  sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) (Z.of_nat len) data (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Err outcome) final trace ->
  exists exc walk t_trap,
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      (s, mem) (Values.Err (context, tt)) (s, mem) t_translate /\
    sail_run handle (Sail.trap context) (s, mem) outcome (s, mem) t_trap /\
    trace = t_translate ++ t_trap /\
    final = (s, mem) /\
    outcome = ST.Trap (ST.register_lookup sail_priv_reg s, context, sail_pc s) /\
    sail_exception_outcome context = HTrap false (exception_code exc) va /\
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransFault exc) /\
    bus_txns_step bus walk ram ram /\
    Sv39EquivWalkRun.ptw_read_txns base size t_translate = walk /\
    (forall sbuf rest bytes,
      scalar_write_ranges translate_addr_direct cfg cs priv sbuf (hart_tlb h) ((va, len) :: rest)
        bytes walk (StoreFault exc va sbuf (hart_tlb h))).
Proof.
  intros board cfg handle base size bus cs priv eff mem Hsize Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal Hinfo Htranslation Hactual.
  pose proof Htranslation as Htranslate_source.
  rewrite Hinfo in Htranslate_source.
  change (sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (pmp_sail_access AccStore) (pmp_sail_priv eff))
    (s, mem) (Values.Err (context, tt)) translated t_translate) in Htranslate_source.
  destruct (scalar_exact_board_translation_reflects ram_size 0 h s rom ram AccStore va
    (Values.Err (context, tt)) translated t_translate
    Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Sv39PermStore Htranslate_source)
    as (walk & [pa tlb' | exc] & Hsource & Hbus & Hprojection & Houtcome).
  { destruct Houtcome as (Himpossible & _). discriminate Himpossible. }
  destruct Houtcome as (reflected & fault & Herror & Htranslated & Hbits & Hva & _ & Hfault & _).
  injection Herror as Hcontext. subst reflected translated.
  assert (Hcause : Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
    Z_to_bv 6 (exception_code (sv39_walk_exception AccStore fault))).
  { rewrite Hfault. exact Hbits. }
  destruct (scalar_sv39_fault_context_outcome false fault context va Hcause Hva) as [_ Hlabel].
  change (sail_exception_outcome context = HTrap false (exception_code (sv39_walk_exception AccStore fault)) va)
    in Hlabel.
  rewrite Hfault in Hlabel.
  assert (Hcanonical : exists tr, sail_run handle (Sail.trap context) (s, mem)
    (ST.Trap (ST.register_lookup sail_priv_reg s, context, sail_pc s)) (s, mem) tr).
  { unfold Sail.trap, sail_priv_reg, sail_pc. eexists.
    econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Hcanonical as [t_trap Hcanonical].
  pose proof (sail_translate_and_write_scalar_translation_fault handle va (Z.of_nat len) data ai
    context (s, mem) (s, mem) (s, mem)
    (ST.Trap (ST.register_lookup sail_priv_reg s, context, sail_pc s)) t_translate t_trap
    Htranslation Hcanonical) as Hexpected.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hexpected) as (Hresult & Hendpoint & Htrace).
  injection Hresult as Hresult. subst outcome.
  exists exc, walk, t_trap.
  split; [exact Htranslation|]. split; [exact Hcanonical|]. split; [exact Htrace|].
  split; [exact Hendpoint|]. split; [reflexivity|]. split; [exact Hlabel|].
  split; [exact Hsource|]. split; [exact Hbus|]. split; [exact Hprojection|].
  intros sbuf rest bytes. now apply ScalarWriteRangesTranslationFault.
Qed.

Theorem scalar_exact_board_translated_store_error_reflects_translation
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
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls ram_size s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) (Z.of_nat len) data (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Err outcome) final trace ->
  (exists context exc walk t_translate t_trap,
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      (s, mem) (Values.Err (context, tt)) (s, mem) t_translate /\
    sail_run handle (Sail.trap context) (s, mem) outcome (s, mem) t_trap /\
    trace = t_translate ++ t_trap /\
    final = (s, mem) /\
    outcome = ST.Trap (ST.register_lookup sail_priv_reg s, context, sail_pc s) /\
    sail_exception_outcome context = HTrap false (exception_code exc) va /\
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransFault exc) /\
    bus_txns_step bus walk ram ram /\
    Sv39EquivWalkRun.ptw_read_txns base size t_translate = walk /\
    (forall sbuf rest bytes,
      scalar_write_ranges translate_addr_direct cfg cs priv sbuf (hart_tlb h) ((va, len) :: rest)
        bytes walk (StoreFault exc va sbuf (hart_tlb h)))) \/
  (exists pa pbmt translated t_translate,
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      (s, mem) (Values.Ok (pa, pbmt, tt)) translated t_translate).
Proof.
  intros board cfg handle base size bus cs priv eff mem Hsize Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal Hinfo Hactual.
  destruct (scalar_translate_and_write_regular_fault_subruns handle (ST.Virtaddr va)
    (Z.of_nat len) data ai (s, mem) outcome final trace Hactual)
    as [(context & translated & t_translate & t_trap & Htranslation & Htrap & Htrace)
      | [(pa & pbmt & translated & fault_pa & exception & ea_state & t_translate & t_ea
          & fault_va & addressed & t_addr & t_trap & Htranslation & _)
        | (pa & pbmt & translated & addressed & ea_state & fault_pa & exception & t_translate
            & t_ea & t_value & fault_va & exception_state & t_addr & t_trap & Htranslation & _)]].
  - left.
    destruct (scalar_exact_board_store_translation_error_reflects ram_size h s rom ram va len ai
      data context translated t_translate outcome final trace Hsize Hhart Hcache Hpaging Hsatp
      Hcontrols Hlegal Hinfo Htranslation Hactual) as (exc & walk & reflected_trap & Hreflected).
    now exists context, exc, walk, t_translate, reflected_trap.
  - right. now exists pa, pbmt, translated, t_translate.
  - right. now exists pa, pbmt, translated, t_translate.
Qed.
