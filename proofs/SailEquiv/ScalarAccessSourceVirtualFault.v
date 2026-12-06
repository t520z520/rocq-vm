(** * Scalar virtual faults realized from source translation *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement PCBridge ClockBridge
  ScalarAccessPaging ScalarAccessDirectTranslationCache ScalarAccessSourceWalk
  ScalarAccessSourceRamTrace ScalarAccessSourceFaultWalk ScalarAccessSourceTranslationFault
  ScalarAccessVirtualTranslationFault ScalarAccessSv39PageFault
  Sv39EquivWalkBody Sv39EquivWalkRun.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_source_direct_load_translation_fault bcfg cfg h s rom ram va w txns exc :
  let cs := hart_csr h in
  let tlb := hart_tlb h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  scalar_paging_registers cs eff s ->
  (pmp_sail_priv eff = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  scalar_ram_pte_reads_paired cfg cs base size va s ram ->
  scalar_pte_denials_paired cfg cs base size va s ram ->
  translate_addr_direct cfg cs tlb priv AccLoad va txns (TransFault exc) ->
  Forall scalar_ram_load_store_success txns ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  (is_aligned va w = true \/ cfg_sail_scalar_access cfg = true) ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  exists context fault trace,
    load_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb va w txns
      (LoadFault exc va tlb) /\
    sv39_walk_exception AccLoad fault = exc /\
    sail_exception_outcome context = HTrap false (exception_code exc) va /\
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s, context, sail_pc s)))
      (s, mem) trace.
Proof.
  intros cs tlb priv eff base size mem ai Hrel Hcache Hprofile Huser Hsse Hpbmt Hread
    Hdeny Hsource Hsuccess Hbus Hpolicy Hrange.
  destruct (scalar_source_direct_translation_fault_runs_sail bcfg cfg h s rom ram AccLoad
    va txns exc Hrel Hcache Hprofile Sv39PermLoad Huser Hsse Hpbmt Hread Hdeny Hsource Hsuccess Hbus)
    as (walk_trace & context & fault & Hwalk & Htrace & Hcause & Hva & Hgva & Hfault & _).
  rewrite <- Hfault in Hcause.
  destruct (scalar_sv39_fault_context_outcome true fault context va Hcause Hva) as [_ Hout].
  change (sail_exception_outcome context =
    HTrap false (exception_code (sv39_walk_exception AccLoad fault)) va) in Hout.
  rewrite Hfault in Hout.
  destruct (sail_scalar_is_vmem_active_board bcfg mem cs eff s Hprofile) as [paging_trace Hpaging].
  destruct (scalar_virtual_load_translation_fault_agrees bcfg cfg translate_addr_direct
    cs priv (hart_sbuf h) tlb s mem s mem va w ai txns exc context paging_trace walk_trace
    Hpolicy Hrange Hsource Hout Hpaging Hwalk) as (trace & Hload & Hobs & Hrun).
  exists context, fault, trace. repeat split; assumption.
Qed.

Theorem scalar_source_direct_store_translation_fault bcfg cfg h s rom ram va w
    (data : mword (8 * width_bytes_Z w)) bytes txns exc :
  let cs := hart_csr h in
  let tlb := hart_tlb h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  scalar_paging_registers cs eff s ->
  (pmp_sail_priv eff = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  scalar_ram_pte_reads_paired cfg cs base size va s ram ->
  scalar_pte_denials_paired cfg cs base size va s ram ->
  translate_addr_direct cfg cs tlb priv AccStore va txns (TransFault exc) ->
  Forall scalar_ram_load_store_success txns ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  (is_aligned va w = true \/ cfg_sail_scalar_access cfg = true) ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  exists context fault trace,
    store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb va w bytes txns
      (StoreFault exc va (hart_sbuf h) tlb) /\
    sv39_walk_exception AccStore fault = exc /\
    sail_exception_outcome context = HTrap false (exception_code exc) va /\
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s, context, sail_pc s)))
      (s, mem) trace.
Proof.
  intros cs tlb priv eff base size mem ai Hrel Hcache Hprofile Huser Hsse Hpbmt Hread
    Hdeny Hsource Hsuccess Hbus Hpolicy Hrange.
  destruct (scalar_source_direct_translation_fault_runs_sail bcfg cfg h s rom ram AccStore
    va txns exc Hrel Hcache Hprofile Sv39PermStore Huser Hsse Hpbmt Hread Hdeny Hsource Hsuccess Hbus)
    as (walk_trace & context & fault & Hwalk & Htrace & Hcause & Hva & Hgva & Hfault & _).
  rewrite <- Hfault in Hcause.
  destruct (scalar_sv39_fault_context_outcome false fault context va Hcause Hva) as [_ Hout].
  change (sail_exception_outcome context =
    HTrap false (exception_code (sv39_walk_exception AccStore fault)) va) in Hout.
  rewrite Hfault in Hout.
  destruct (sail_scalar_is_vmem_active_board bcfg mem cs eff s Hprofile) as [paging_trace Hpaging].
  destruct (scalar_virtual_store_translation_fault_agrees bcfg cfg translate_addr_direct
    cs priv (hart_sbuf h) tlb s mem s mem va w data ai bytes txns exc context paging_trace walk_trace
    Hpolicy Hrange Hsource Hout Hpaging Hwalk) as (trace & Hstore & Hobs & Hrun).
  exists context, fault, trace. repeat split; assumption.
Qed.
