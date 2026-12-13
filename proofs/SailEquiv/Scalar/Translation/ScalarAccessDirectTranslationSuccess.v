(** * Choosing the same successful Sv39 translation on both models *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus FenceEquiv ScalarAccessPaging
  ScalarAccessDirectTranslationCache Sv39EquivWalkBody Sv39EquivWalkRun.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

Theorem scalar_direct_sv39_success_from_lookup_and_walk bcfg cfg h s rom ram access va :
  let cs := hart_csr h in
  let tlb := hart_tlb h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv access in
  let sail_priv := pmp_sail_priv eff in
  let sail_access := pmp_sail_access access in
  let asid := satp_asid (csr_satp cs) in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_access access sail_access ->
  (sail_priv = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  (forall e, tlb_direct_lookup tlb asid va = Some e ->
    pte_check_perm cs eff access (tlb_pte e) = true) ->
  (tlb_direct_lookup tlb asid va = None ->
    exists walk level pte, sv39_success_walk_reads cfg cs eff access base size va s ram
      2 table walk level pte) ->
  exists pa tlb' txns s' tr,
    translate_addr_direct cfg cs tlb priv access va txns (TransOk pa tlb') /\
    sail_run (sail_scalar_physical_effects bcfg) (Sail.translateAddr (ST.Virtaddr va) sail_access sail_priv)
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) tr /\
    ptw_read_txns base size tr = txns /\
    bus_txns_step (ram_bus_step base size) txns ram ram /\
    R_hart (set_tlb h tlb') s' /\
    R_scalar_direct_translation_cache tlb' s' /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r s' = ST.register_lookup r s).
Proof.
  intros cs tlb priv eff sail_priv sail_access asid table base size mem
    Hrel Hcache Hprofile Hactive Hcanon Haccess Huser Hsse Hpbmt Hhit Hmiss.
  assert (Hnonmachine : eff <> PrivM).
  { intro Hmachine. unfold translation_active in Hactive. rewrite Hmachine in Hactive.
    discriminate Hactive. }
  destruct (Hprofile Hnonmachine) as (_ & Hmisa & Hsxl & _).
  assert (Hpriv : sv39_permission_priv eff sail_priv)
    by (unfold sail_priv; destruct eff; [constructor | constructor | contradiction]).
  destruct (tlb_direct_lookup tlb asid va) as [e|] eqn:Hlookup.
  - destruct (scalar_sv39_cached_from_direct_translation_cache bcfg cfg h s rom ram access va
      sail_access sail_priv e Hrel Hcache Hactive Hcanon Hpriv Haccess Hmisa Hsxl Huser Hsse
      Hpbmt Hlookup (Hhit e eq_refl)) as (Hsource & _ & tr & Hrun & Htrace & Hrelated_cache).
    exists (pte_compose_paddr (tlb_level e) (tlb_pte e) va), tlb, [], s, tr.
    split; [exact Hsource|]. split; [exact Hrun|]. split; [exact Htrace|].
    split; [constructor|].
    assert (Hsame : set_tlb h tlb = h) by (unfold tlb; destruct h; reflexivity).
    rewrite Hsame. split; [exact Hrel|]. split; [exact Hrelated_cache|]. reflexivity.
  - destruct (Hmiss eq_refl) as (walk & level & pte & Hwalk).
    destruct (scalar_sv39_walk_preserves_direct_translation_cache bcfg cfg h s rom ram access va
      sail_access sail_priv walk level pte Hrel Hcache Hactive Hcanon Hpriv Haccess Hlookup Hmisa
      Hsxl Huser Hsse Hpbmt Hwalk) as (Hsource & _ & s' & tr & Hrun & Htrace & Hbus &
        Hrelated & Hrelated_cache & Hframe).
    do 5 eexists. split; [exact Hsource|]. split; [exact Hrun|].
    split; [exact Htrace|]. split; [exact Hbus|]. split; [exact Hrelated|].
    split; assumption.
Qed.
