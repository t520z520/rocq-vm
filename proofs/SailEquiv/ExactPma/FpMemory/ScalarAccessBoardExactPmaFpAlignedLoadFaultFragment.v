(** * Decompose an aligned FP load fault into its single translation/read fragment *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus
  ScalarAccessFpLoadExecution
  ScalarAccessDirectTranslationCache
  PmpEquiv
  HartStateEquiv
  ScalarPagingProfilePreservation ScalarMstatusModePreservation
  SatpModePreservation
  ScalarAccessPointerMask
  ScalarAccessBoardExactPmaLoadTranslationErrorReflect
  ScalarAccessBoardExactPmaLoadTranslationContext
  ScalarAccessBoardExactPmaDataTranslationTrap
  ScalarAccessOrdinaryTrapHandler
  ScalarAccessVirtualTranslationFault
  ClockBridge
  SailRunDeterminism
  PCBridge
  BoundaryOutcomeAgreement
  ScalarAccessBoardControls Sv39EquivWalkRun ScalarAccessBoardExactPmaTranslationReflect
  Sv39EquivPmpScan
  ScalarAccessBoardExactPmaFpAlignedLoadBody ScalarAccessBoardExactPmaObservedSingletonLoadTranslationTrap.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_fp_aligned_load_fault_fragment
    h s rom ram fmt (rs : reg_id) (imm : bv 12) outcome final trace paging_trace :
  let w := scalar_fp_access_width fmt in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  R_hart h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = true ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) (translation_active cs eff) (s, mem) paging_trace ->
  sail_run handle
    (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) false false false)
    (s, mem) (Values.Err outcome) final trace ->
  exists error t_info t_addr t_pre t_page t_fragment,
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) (width_bytes_Z w)
      (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err error) final t_fragment /\
    outcome = Sail.with_excinst_offset error (ST.Virtaddr va) /\
    trace = t_info ++ t_addr ++ (t_pre ++ t_page ++ t_fragment).
Proof.
  intros w cs eff va mem ai Hhart Hpaging Hsatp Hstatus Hpmm Haligned Hranges Hactive Hrun.
  eapply scalar_exact_board_singleton_load_virtual_fault_fragment; eauto.
Qed.

(** Turn the classifier's direct translation fault into the source-side
    aligned load fault required by the labelled FP step. *)
Theorem scalar_exact_board_fp_aligned_load_fault_source_data
    h s rom ram fmt (rs : reg_id) (imm : bv 12) exc context walk
    paging_trace walk_trace :
  let w := scalar_fp_access_width fmt in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let paged := translation_active cs eff in
  is_aligned va w = true ->
  scalar_virtual_ranges paged va w = [(va, width_bytes w)] ->
  sail_exception_outcome context = HTrap false (exception_code exc) va ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) paged (s, mem) paging_trace ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransFault exc) ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
    (ST.AccessInfo_eff_privilege ai)) (s, mem) (Values.Err (context, tt))
    (s, mem) walk_trace ->
  load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w walk
    (LoadFault exc va (hart_tlb h)).
Proof.
  intros w cs priv eff va mem ai paged Haligned Hranges Hlabel Hactive Hfault Hwalk.
  destruct (scalar_virtual_load_translation_fault_agrees board cfg translate_addr_direct
    cs priv [] (hart_tlb h) s mem s mem va w ai walk exc context paging_trace walk_trace
    (or_introl Haligned) Hranges Hfault Hlabel Hactive Hwalk)
    as (trace & Hload & _ & _).
  exact Hload.
Qed.

Theorem scalar_exact_board_fp_aligned_load_error_classifies
    h s rom ram fmt (rs : reg_id) (imm : bv 12) outcome final trace paging_trace :
  let w := scalar_fp_access_width fmt in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = true ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) (translation_active cs eff) (s, mem) paging_trace ->
  sail_run handle
    (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) false false false)
    (s, mem) (Values.Err outcome) final trace ->
  (exists error context exc walk t_translate t_trap,
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) (width_bytes_Z w)
      (ST.Load ST.Data) ai false false false) (s, mem) (Values.Err error) final
      (t_translate ++ t_trap) /\
    outcome = Sail.with_excinst_offset error (ST.Virtaddr va) /\
    final = (s, mem) /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
      (ST.AccessInfo_eff_privilege ai)) (s, mem) (Values.Err (context, tt)) (s, mem) t_translate /\
    sail_run handle (Sail.trap context) (s, mem) error (s, mem) t_trap /\
    error = ST.Trap (ST.register_lookup sail_priv_reg s, context, sail_pc s) /\
    (exists exception, scalar_address_exception exc exception /\
      context = scalar_address_exception_context exception va) /\
    sail_exception_outcome context = HTrap false (exception_code exc) va /\
    translate_addr_direct cfg cs (hart_tlb h) (hart_priv h) AccLoad va walk (TransFault exc) /\
    bus_txns_step bus walk ram ram /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) t_translate = walk /\
    load_scalar_using translate_addr_direct cfg cs (hart_priv h) [] (hart_tlb h) va w walk
      (LoadFault exc va (hart_tlb h))) \/
  (exists error pa pbmt translated t_translate fault_pa exception read_state t_read
      fault_va addressed t_addr t_trap,
    outcome = Sail.with_excinst_offset error (ST.Virtaddr va) /\
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) (width_bytes_Z w)
      (ST.Load ST.Data) ai false false false) (s, mem) (Values.Err error) final
      (t_translate ++ t_read ++ t_addr ++ t_trap) /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
      (ST.AccessInfo_eff_privilege ai)) (s, mem) (Values.Ok (pa, pbmt, tt)) translated t_translate /\
    sail_run handle (Sail.mem_read (ST.Load ST.Data) pbmt (ST.AccessInfo_eff_privilege ai)
      pa (width_bytes_Z w) false false false) translated (Values.Err (fault_pa, exception))
      read_state t_read /\
    sail_run handle (Sail.exception_vaddr ai (ST.Virtaddr va) pa fault_pa)
      read_state fault_va addressed t_addr /\
    sail_run handle (Sail.memory_exception exception fault_va ai) addressed error final t_trap).
Proof.
  intros w cs eff va mem ai Hhart Hcache Hpaging Hsatp Hstatus Hcontrols Hlegal Hpmm
    Haligned Hranges Hactive Hrun.
  destruct (scalar_exact_board_fp_aligned_load_fault_fragment h s rom ram fmt rs imm
    outcome final trace paging_trace Hhart Hpaging Hsatp Hstatus Hpmm Haligned Hranges Hactive Hrun)
    as (error & t_info & t_addr & t_pre & t_page & t_fragment & Hfragment & Houter & _).
  destruct (scalar_exact_board_load_fragment_error_reflects_translation 0x80000000
    h s rom ram va (width_bytes w) ai error final t_fragment
    ltac:(lia) Hhart Hcache Hpaging Hsatp Hcontrols Hlegal eq_refl Hfragment)
    as [Htranslation | Hphysical].
  - destruct Htranslation as (context & exc & walk & t_translate & t_trap & Htranslated
      & Htrap & Htrace & Hfinal & Herror & Hlabel & Hfault & Hbus & Hprojection & _).
    left. exists error, context, exc, walk, t_translate, t_trap.
    rewrite Htrace in Hfragment.
    assert (Hsource_load : load_scalar_using translate_addr_direct cfg cs (hart_priv h)
      [] (hart_tlb h) va w walk (LoadFault exc va (hart_tlb h))).
    { exact (scalar_exact_board_fp_aligned_load_fault_source_data h s rom ram fmt rs imm
        exc context walk paging_trace t_translate Haligned Hranges Hlabel Hactive Hfault Htranslated). }
    destruct (scalar_exact_board_load_translation_fault_context h s rom ram va walk exc
      Hhart Hcache Hcontrols Hpaging Hsatp Hlegal Hfault Hbus)
      as (address_exception & canonical_trace & Haddress_kind & Hcanonical_run & _).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Htranslated Hcanonical_run)
      as (Htranslated_result & _ & _).
    injection Htranslated_result as Hcontext. subst context.
    split; [exact Hfragment|]. split; [exact Houter|]. split; [exact Hfinal|].
    split; [exact Htranslated|]. split; [exact Htrap|]. split; [exact Herror|].
    split; [exists address_exception; split; [exact Haddress_kind|reflexivity]|].
    split; [exact Hlabel|]. split; [exact Hfault|]. split; [exact Hbus|].
    split; [exact Hprojection|exact Hsource_load].
  - destruct Hphysical as (pa & pbmt & translated & t_translate & fault_pa & exception
      & read_state & t_read & fault_va & addressed & t_addr' & t_trap & Htranslated
      & Hread & Haddress & Hmemory & Htrace).
    right. exists error, pa, pbmt, translated, t_translate, fault_pa, exception,
      read_state, t_read, fault_va, addressed, t_addr', t_trap.
    rewrite Htrace in Hfragment.
    exact (conj Houter (conj Hfragment (conj Htranslated (conj Hread
      (conj Haddress Hmemory))))).
Qed.
