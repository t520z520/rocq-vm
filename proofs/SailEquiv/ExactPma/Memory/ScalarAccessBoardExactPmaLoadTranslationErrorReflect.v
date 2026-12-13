(** * Reflect an actual LOAD translation error to its served source range *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv ClockBridge PCBridge
  SeqMacroOutcome BoundaryOutcomeAgreement ScalarAccessSv39PageFault
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessReadFaultSubruns.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_load_fragment_error_reflects_translation
    ram_size h s rom ram (va : vaddr) (len : nat) ai error final trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let bus := ram_bus_step base size in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory rom ram in
  let actual_eff := ST.AccessInfo_eff_privilege ai in
  let av := ST.Virtaddr va in
  let width := Z.of_nat len in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls ram_size s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  actual_eff = pmp_sail_priv eff ->
  sail_run handle (Sail.translate_and_read_value av width (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Err error) final trace ->
  (exists context exc walk t_translate t_trap,
    sail_run handle (Sail.translateAddr av (ST.Load ST.Data) actual_eff)
      (s, mem) (Values.Err (context, tt)) (s, mem) t_translate /\
    sail_run handle (Sail.trap context) (s, mem) error (s, mem) t_trap /\
    trace = t_translate ++ t_trap /\
    final = (s, mem) /\
    error = ST.Trap (ST.register_lookup sail_priv_reg s, context, sail_pc s) /\
    sail_exception_outcome context = HTrap false (exception_code exc) va /\
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransFault exc) /\
    bus_txns_step bus walk ram ram /\
    Sv39EquivWalkRun.ptw_read_txns base size t_translate = walk /\
    (forall sbuf rest,
      scalar_read_ranges translate_addr_direct cfg cs priv sbuf (hart_tlb h) ((va, len) :: rest)
        walk (LoadFault exc va (hart_tlb h)))) \/
  (exists pa pbmt translated t_translate fault_pa exception read_state t_read
      fault_va addressed t_addr t_trap,
    sail_run handle (Sail.translateAddr av (ST.Load ST.Data) actual_eff)
      (s, mem) (Values.Ok (pa, pbmt, tt)) translated t_translate /\
    sail_run handle (Sail.mem_read (ST.Load ST.Data) pbmt actual_eff pa width false false false)
      translated (Values.Err (fault_pa, exception)) read_state t_read /\
    sail_run handle (Sail.exception_vaddr ai av pa fault_pa)
      read_state fault_va addressed t_addr /\
    sail_run handle (Sail.memory_exception exception fault_va ai)
      addressed error final t_trap /\
    trace = t_translate ++ t_read ++ t_addr ++ t_trap).
Proof.
  intros board cfg handle base size bus cs priv eff mem actual_eff av width
    Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo Hactual.
  destruct (scalar_translate_and_read_fault_subruns handle av width ai (s, mem) final trace error Hactual)
    as [(context & translated & t_translate & t_trap & Htranslated & Htrap & Htrace)
      | Hphysical].
  2: { right. exact Hphysical. }
  left.
  pose proof Htranslated as Hsource_translate.
  change (sail_run handle (Sail.translateAddr av (ST.Load ST.Data) actual_eff)
    (s, mem) (Values.Err (context, tt)) translated t_translate) in Hsource_translate.
  rewrite Hinfo in Hsource_translate.
  destruct (scalar_exact_board_translation_reflects ram_size 0 h s rom ram AccLoad va
    (Values.Err (context, tt)) translated t_translate Hsize Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal Sv39PermLoad Hsource_translate)
    as (walk & [pa tlb' | exc] & Hsource & Hbus & Hprojection & Hresult).
  { destruct Hresult as (Himpossible & _). discriminate Himpossible. }
  destruct Hresult as (reflected & fault & Herror & Hstate & Hcode & Hva & _ & Hfault & _).
  injection Herror as Hcontext. subst reflected translated.
  assert (Hcause : Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
    Z_to_bv 6 (exception_code (sv39_walk_exception AccLoad fault))).
  { rewrite Hfault. exact Hcode. }
  destruct (scalar_sv39_fault_context_outcome true fault context va Hcause Hva) as [_ Hlabel].
  change (sail_exception_outcome context =
    HTrap false (exception_code (sv39_walk_exception AccLoad fault)) va) in Hlabel.
  rewrite Hfault in Hlabel.
  assert (Hcanonical : exists tr, sail_run handle (Sail.trap context) (s, mem)
    (ST.Trap (ST.register_lookup sail_priv_reg s, context, sail_pc s)) (s, mem) tr).
  { unfold Sail.trap, sail_priv_reg, sail_pc. eexists.
    econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Hcanonical as [expected_trace Hcanonical].
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Htrap Hcanonical) as (Htrap_error & Hfinal & _).
  subst final.
  exists context, exc, walk, t_translate, t_trap.
  split; [exact Htranslated|]. split; [exact Htrap|]. split; [exact Htrace|].
  split; [reflexivity|]. split; [exact Htrap_error|]. split; [exact Hlabel|].
  split; [exact Hsource|]. split; [exact Hbus|]. split; [exact Hprojection|].
  intros sbuf rest. now apply ScalarReadRangesTranslationFault.
Qed.
