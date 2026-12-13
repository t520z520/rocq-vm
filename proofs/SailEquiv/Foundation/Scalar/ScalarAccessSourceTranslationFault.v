(** * Realizing a failed source direct translation in Sail *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessFetchExceptionContext SailBridge SailRun HartStateEquiv
  MachineRegisterEquiv PmpEquiv SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessPaging ScalarAccessDirectTlbLookup ScalarAccessDirectTranslationCache
  ScalarAccessDirectTranslationFault ScalarAccessSourceWalk ScalarAccessSourceRamTrace
  ScalarAccessSourceFaultWalk Sv39Equiv Sv39EquivWalkBody Sv39EquivWalkRun Sv39EquivTranslateFault.

Import ListNotations Sv39EquivWalkRun Sv39Equiv.
Open Scope Z_scope.

Theorem scalar_source_direct_translation_fault_runs_sail bcfg cfg h s rom ram access va txns exc :
  let cs := hart_csr h in
  let tlb := hart_tlb h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv access in
  let sail_priv := pmp_sail_priv eff in
  let sail_access := pmp_sail_access access in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  scalar_paging_registers cs eff s ->
  sv39_permission_access access sail_access ->
  (sail_priv = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  scalar_ram_pte_reads_paired cfg cs base size va s ram ->
  scalar_pte_denials_paired cfg cs base size va s ram ->
  translate_addr_direct cfg cs tlb priv access va txns (TransFault exc) ->
  Forall scalar_ram_load_store_success txns ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  exists tr context fault,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.translateAddr (ST.Virtaddr va) sail_access sail_priv)
      (s, mem) (Values.Err (context, tt)) (s, mem) tr /\
    ptw_read_txns base size tr = txns /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code exc) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false /\
    sv39_walk_exception access fault = exc /\
    (exists exception, context = Sail.make_exception_context exception va false None).
Proof.
  intros cs tlb priv eff sail_priv sail_access base size mem Hrel Hcache Hprofile
    Haccess Huser Hsse Hpbmt Hreads Hdenials Hsource Hsuccess Hbus.
  assert (Hnonmachine : eff <> PrivM).
  { intro Hmachine. inversion Hsource;
      match goal with
      | H : translation_active _ _ = true |- _ =>
          change (translation_active cs eff = true) in H;
          unfold translation_active in H; rewrite Hmachine in H; discriminate
      end. }
  destruct (Hprofile Hnonmachine) as (Hsatp & Hmisa & Hsxl & _).
  assert (Hpriv : sv39_permission_priv eff sail_priv)
    by (unfold sail_priv; destruct eff; [constructor|constructor|contradiction]).
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs h s Hrel)) as Hstatus.
  inversion Hsource as [ | effective Hactive Hcanon | |
    entry effective Hactive Hcanon Hlookup Hdeny | |
    walk exc' effective Hactive Hcanon Hlookup Hptw]; subst txns exc.
  - destruct (scalar_direct_noncanonical_translation_fault_agrees bcfg cfg cs tlb priv access
      va s rom ram sail_access sail_priv Hactive Hcanon Hpriv Haccess Hsatp Hmisa Hsxl Huser)
      as (_ & _ & tr & context & Hrun & Htrace & Hcause & Hva & Hgva & context_fault & Hbuild).
    exists tr, context, (ST.PTW_No_Permission tt). repeat split; try assumption; try reflexivity.
    exact (sail_s_stage_address_context va (Sail.zeros' 64) sail_access context_fault context Hbuild).
  - destruct (scalar_direct_cached_translation_fault_agrees bcfg cfg cs tlb priv access
      va s rom ram sail_access sail_priv entry Hcache Hactive Hcanon Hpriv Haccess Hsatp Hstatus
      Hmisa Hsxl Huser Hsse Hpbmt Hlookup Hdeny) as (_ & _ & tr & context & Hrun & Htrace & Hcause & Hva & Hgva & context_fault & Hbuild).
    exists tr, context, (ST.PTW_No_Permission tt). repeat split; try assumption; try reflexivity.
    exact (sail_s_stage_address_context va (Sail.zeros' 64) sail_access context_fault context Hbuild).
  - destruct Hcache as [_ Hslots Hcovers Hunique Hpure].
    pose proof (proj1 (scalar_direct_tlb_miss_iff_sail_miss tlb s (satp_asid (csr_satp cs))
      va Hslots Hcovers Hunique Hpure) Hlookup) as Hmiss.
    set (table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs))).
    assert (Hroot : bv_unsigned table = satp_ppn (csr_satp cs)).
    { unfold table. pose proof (sail_satp_ppn_eq (csr_satp cs)) as Hppn.
      unfold to_sail_word in Hppn. exact Hppn. }
    rewrite <- Hroot in Hptw.
    pose proof (scalar_leaf_faults_classified_from_permissions cfg cs eff access base size va s ram
      sail_access sail_priv Hpriv Haccess) as Hleaf.
    destruct (scalar_source_checked_fault_at_root cfg cs eff access base size va s ram table walk
      exc' sail_access sail_priv Hreads Hdenials Hleaf Hptw Hsuccess Hbus)
      as (fault & Hwalk & <-).
    destruct (sv39_translate_canonical_fault_agrees_on_miss_with_context cfg cs tlb priv access
      base size va s ram sail_access sail_priv walk fault Hactive Hcanon Hpriv Haccess Hsatp
      Hstatus Hmiss Hmisa Hsxl Huser Hsse Hpbmt Hwalk)
      as (_ & tr & context & Hrun & Htrace & Hbuild & Hcause & Hva & Hgva).
    exists tr, context, fault. split.
    + exact (pte_read_run_embeds_into_scalar_board bcfg rom _ _ _ _ _ _ Hrun).
    + repeat split; try assumption; try reflexivity.
      exact (sail_s_stage_address_context va (Sail.zeros' 64) sail_access fault context Hbuild).
Qed.
