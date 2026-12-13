(** * Realizing a successful source direct translation in Sail *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus FenceEquiv ScalarAccessPaging
  ScalarAccessBareTranslation ScalarAccessDirectTranslationCache ScalarAccessSourceWalk
  Sv39Equiv Sv39EquivWalkBody Sv39EquivWalkRun.

Import ListNotations Sv39EquivWalkRun Sv39Equiv.
Open Scope Z_scope.

Theorem scalar_source_direct_translation_runs_sail_with_trace bcfg cfg h s rom ram access va txns pa tlb' :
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
  translate_addr_direct cfg cs tlb priv access va txns (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  exists s' tr,
    sail_run (sail_scalar_physical_effects bcfg) (Sail.translateAddr (ST.Virtaddr va) sail_access sail_priv)
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) tr /\
    ptw_read_txns base size tr = txns /\
    R_hart (set_tlb h tlb') s' /\
    R_scalar_direct_translation_cache tlb' s' /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r s' = ST.register_lookup r s).
Proof.
  intros cs tlb priv eff sail_priv sail_access base size mem Hrel Hcache Hprofile
    Haccess Huser Hsse Hpbmt Hreads Hsource Hbus.
  assert (Hsame : set_tlb h tlb = h) by (unfold tlb; destruct h; reflexivity).
  inversion Hsource as [effective Hbare | |entry effective Hactive Hcanon Hlookup Hperm | |
    walk level pte effective Hactive Hcanon Hlookup Hptw|]; subst txns pa tlb'.
  - assert (Hshadow : Sail.is_shadow_stack_access sail_access = ST.returnM false).
    { unfold sail_access in *. destruct Haccess; reflexivity. }
    destruct (sail_scalar_translate_bare_with_trace bcfg cs eff va sail_access s mem base size
      Hprofile Hbare Hshadow)
      as (tr & Hrun & Htrace).
    exists s, tr. split; [exact Hrun|]. split; [exact Htrace|].
    rewrite Hsame. split; [exact Hrel|]. split; [exact Hcache|]. reflexivity.
  - assert (Hnonmachine : eff <> PrivM).
    { intro Hmachine. change (translation_active cs eff = true) in Hactive.
      unfold translation_active in Hactive. now rewrite Hmachine in Hactive. }
    destruct (Hprofile Hnonmachine) as (_ & Hmisa & Hsxl & _).
    assert (Hpriv : sv39_permission_priv eff sail_priv)
      by (unfold sail_priv; destruct eff; [constructor|constructor|contradiction]).
    destruct (scalar_sv39_cached_from_direct_translation_cache bcfg cfg h s rom ram access va
      sail_access sail_priv entry Hrel Hcache Hactive Hcanon Hpriv Haccess Hmisa Hsxl Huser
      Hsse Hpbmt Hlookup Hperm) as (_ & _ & tr & Hrun & Htrace & Hrelated_cache).
    exists s, tr. split; [exact Hrun|]. split; [exact Htrace|].
    rewrite Hsame. split; [exact Hrel|]. split; [exact Hrelated_cache|]. reflexivity.
  - assert (Hnonmachine : eff <> PrivM).
    { intro Hmachine. change (translation_active cs eff = true) in Hactive.
      unfold translation_active in Hactive. now rewrite Hmachine in Hactive. }
    destruct (Hprofile Hnonmachine) as (_ & Hmisa & Hsxl & _).
    assert (Hpriv : sv39_permission_priv eff sail_priv)
      by (unfold sail_priv; destruct eff; [constructor|constructor|contradiction]).
    set (table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs))).
    assert (Hroot : bv_unsigned table = satp_ppn (csr_satp cs)).
    { unfold table. pose proof (sail_satp_ppn_eq (csr_satp cs)) as Hppn.
      unfold to_sail_word in Hppn. exact Hppn. }
    rewrite <- Hroot in Hptw.
    destruct (scalar_source_success_walk_is_checked cfg cs eff access base size va s ram 2 table
      walk level pte Hreads Hptw Hbus) as (depth & <- & Hwalk).
    destruct (scalar_sv39_walk_preserves_direct_translation_cache bcfg cfg h s rom ram access va
      sail_access sail_priv walk depth pte Hrel Hcache Hactive Hcanon Hpriv Haccess Hlookup Hmisa
      Hsxl Huser Hsse Hpbmt Hwalk)
      as (_ & _ & s' & tr & Hrun & Htrace & Hsteps & Hrelated & Hcache' & Hframe).
    exists s', tr. split; [exact Hrun|]. split; [exact Htrace|]. split; [exact Hrelated|].
    split; assumption.
Qed.

Theorem scalar_source_direct_translation_runs_sail bcfg cfg h s rom ram access va txns pa tlb' :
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
  translate_addr_direct cfg cs tlb priv access va txns (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  exists s' tr,
    sail_run (sail_scalar_physical_effects bcfg) (Sail.translateAddr (ST.Virtaddr va) sail_access sail_priv)
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) tr /\
    R_hart (set_tlb h tlb') s' /\
    R_scalar_direct_translation_cache tlb' s' /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r s' = ST.register_lookup r s).
Proof.
  intros cs tlb priv eff sail_priv sail_access base size mem Hrel Hcache Hprofile
    Haccess Huser Hsse Hpbmt Hreads Hsource Hbus.
  destruct (scalar_source_direct_translation_runs_sail_with_trace bcfg cfg h s rom ram
    access va txns pa tlb' Hrel Hcache Hprofile Haccess Huser Hsse Hpbmt Hreads Hsource Hbus)
    as (s' & tr & Hrun & _ & Hrest).
  exists s', tr. now split.
Qed.
