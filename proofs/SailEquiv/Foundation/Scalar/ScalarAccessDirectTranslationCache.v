(** * Preserving the exact direct Sv39 cache across translation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  ScalarAccessSv39Success ScalarAccessDirectTlbFill Sv39EquivWalkBody Sv39EquivPtw FenceEquiv Sv39EquivTlbInvariant Sv39EquivTlbQuery Sv39EquivTranslateFault Sv39EquivPteBusTrace Sv39EquivWalkRun Sv39Equiv DirectSlotsCompatibility
  SailPhysicalBus SailScalarPhysicalBus DirectTlbInvariant ScalarAccessDirectTlbLookup
  ScalarAccessSv39DirectMiss ScalarAccessSv39DirectHit Sv39EquivTlbHit Sv39EquivTlbFill Sv39EquivPteRead.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Import ListNotations Sv39Equiv Sv39EquivWalkRun.
Open Scope Z_scope.

(** The source and generated Sail states use the same occupied slots.
    The validity and stage constraints support lookup and translation. *)
Record R_scalar_direct_translation_cache (tlb : TlbState) (s : ST.regstate) : Prop := {
  scalar_cache_valid : R_sv39_tlb_well_formed tlb s;
  scalar_cache_slots : R_sv39_direct_tlb_slots tlb s;
  scalar_cache_sources : R_sv39_direct_tlb_sources tlb s;
  scalar_cache_unique : tlb_slot_unique tlb;
  scalar_cache_s_stage : R_sv39_s_stage_pure s
}.

Theorem scalar_reset_establishes_direct_translation_cache base size s ram :
  exists tr,
    sail_run (registers_and_pte_reads base size) (Sail.reset_TLB tt)
      (s, ram) tt (sail_sv39_tlb_reset_regs s, ram) tr /\
    ptw_read_txns base size tr = [] /\
    R_scalar_direct_translation_cache (∅ : TlbState) (sail_sv39_tlb_reset_regs s).
Proof.
  destruct (sail_sv39_tlb_reset_establishes base size s ram) as (tr & Hrun & Htxns & Hvalid).
  exists tr. split; [exact Hrun|]. split; [exact Htxns|].
  constructor.
  - exact Hvalid.
  - intros slot sent Hrange Hread _. rewrite sail_sv39_tlb_reset_slots in Hread. discriminate.
  - intros e Hin. apply elem_of_empty in Hin. contradiction.
  - intros e e' Hin. apply elem_of_empty in Hin. contradiction.
  - apply scalar_sv39_tlb_reset_is_s_stage_pure.
Qed.

Theorem scalar_sv39_walk_preserves_direct_translation_cache bcfg cfg h s rom ram
    vm_access va access priv txns leaf_level leaf_pte :
  let cs := hart_csr h in
  let tlb := hart_tlb h in
  let vm_priv := hart_priv h in
  let eff := effective_priv cs vm_priv vm_access in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  let asid := satp_asid (csr_satp cs) in
  let pa := pte_compose_paddr (level_of_nat leaf_level) leaf_pte va in
  let entry := BuildTlbEntry asid (va_vpn va) (level_of_nat leaf_level) leaf_pte
    (ptw_trace_global txns) in
  let relaxed_tlb := {[entry]} ∪ tlb in
  let direct_tlb := tlb_direct_fill tlb entry in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv eff priv ->
  sv39_permission_access vm_access access ->
  tlb_direct_lookup tlb asid va = None ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) s))
    (MachineWord.N_to_word 1 1) = true ->
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) =
    MachineWord.N_to_word 2 2 ->
  (priv = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  sv39_success_walk_reads cfg cs eff vm_access base size va s ram
    2 table txns leaf_level leaf_pte ->
  translate_addr_direct cfg cs tlb vm_priv vm_access va txns (TransOk pa direct_tlb) /\
  translate_addr cfg cs tlb vm_priv vm_access va txns (TransOk pa relaxed_tlb) /\
  exists s' tr,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, mem)
      (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) tr /\
    ptw_read_txns base size tr = txns /\
    bus_txns_step (ram_bus_step base size) txns ram ram /\
    R_hart (set_tlb h direct_tlb) s' /\
    R_scalar_direct_translation_cache direct_tlb s' /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r s' = ST.register_lookup r s).
Proof.
  intros cs tlb vm_priv eff table asid pa entry relaxed_tlb direct_tlb base size mem
    Hrel Hcache Hactive Hcanon Hpriv Haccess Hdirectmiss Hmisa Hsxl Huser Hsse Hpbmt Hreads.
  destruct Hcache as [Hvalid Hslots Hcovers Hunique Hpure].
  assert (Hsailmiss : s_stage_tlb_misses s asid (Sail.zeros' 14) (va_vpn va)).
  { apply (proj1 (scalar_direct_tlb_miss_iff_sail_miss tlb s asid va Hslots Hcovers Hunique Hpure)).
    exact Hdirectmiss. }
  destruct (scalar_sv39_walk_direct_miss_success_agrees bcfg cfg h s rom ram vm_access va access priv
    txns leaf_level leaf_pte Hrel Hvalid Hslots Hcovers Hactive Hcanon Hpriv Haccess Hsailmiss
    Hdirectmiss Hmisa Hsxl Huser Hsse Hpbmt Hreads)
    as (Hdirect & Hrelaxed & s' & tr & Hrun & Htrace & Hbus & Hhart & _ & Hvalid' & Hslots' &
        Hcovers' & Hframe & pte_addr & Hfilled).
  split; [exact Hdirect|]. split; [exact Hrelaxed|].
  exists s', tr. split; [exact Hrun|]. split; [exact Htrace|]. split; [exact Hbus|].
  split; [exact Hhart|]. split; [|exact Hframe].
  constructor; try assumption.
  - apply tlb_slot_unique_direct_fill. exact Hunique.
  - rewrite Hfilled. now apply scalar_sv39_tlb_fill_preserves_s_stage_purity.
Qed.

Theorem scalar_direct_cache_hit_facts tlb s asid va e :
  R_scalar_direct_translation_cache tlb s ->
  tlb_direct_lookup tlb asid va = Some e ->
  e ∈ tlb /\
  tlb_entry_matches_va e asid va = true /\
  pte_is_valid_shape (tlb_pte e) = true /\
  pte_is_leaf (tlb_pte e) = true /\
  exists sent, R_sv39_tlb_hit_entry e sent /\
    vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
      (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage) = Some sent.
Proof.
  intros [Hvalid Hslots Hcovers Hunique Hpure] Hdirect.
  unfold tlb_direct_lookup in Hdirect.
  destruct (tlb_direct_slot_entry tlb (tlb_va_slot va)) as [found|] eqn:Hfind; [|discriminate].
  destruct (tlb_entry_matches_va found asid va) eqn:Hmatch; [|discriminate].
  injection Hdirect as <-.
  destruct (tlb_direct_slot_entry_sound _ _ _ Hfind) as [Hin Hslot].
  destruct (Hcovers _ Hin) as (sent & Hread & Hentry).
  assert (Hbound : 0 <= tlb_entry_slot found < 64).
  { rewrite Hslot, tlb_va_slot_sail_hash. apply sv39_tlb_hash_bounds. }
  destruct (proj2 Hvalid _ _ Hbound Hread (Hpure _ _ Hbound Hread)) as (Hshape & Hleaf & Hglobal).
  assert (Hpte : ST.TLB_Entry_pte sent = tlb_pte found).
  { exact (sv39_tlb_hit_pte _ _ Hentry). }
  rewrite Hpte in Hshape, Hleaf.
  rewrite Hslot, tlb_va_slot_sail_hash in Hread.
  repeat match goal with |- _ /\ _ => split end; try assumption.
  exists sent. auto.
Qed.

Theorem scalar_sv39_cached_from_direct_translation_cache bcfg cfg h s rom ram
    vm_access va access priv e :
  let cs := hart_csr h in
  let tlb := hart_tlb h in
  let vm_priv := hart_priv h in
  let eff := effective_priv cs vm_priv vm_access in
  let asid := satp_asid (csr_satp cs) in
  let pa := pte_compose_paddr (tlb_level e) (tlb_pte e) va in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv eff priv ->
  sv39_permission_access vm_access access ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) s))
    (MachineWord.N_to_word 1 1) = true ->
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) =
    MachineWord.N_to_word 2 2 ->
  (priv = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  tlb_direct_lookup tlb asid va = Some e ->
  pte_check_perm cs eff vm_access (tlb_pte e) = true ->
  translate_addr_direct cfg cs tlb vm_priv vm_access va [] (TransOk pa tlb) /\
  translate_addr cfg cs tlb vm_priv vm_access va [] (TransOk pa tlb) /\
  exists tr,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, mem)
      (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s, mem) tr /\
    ptw_read_txns base size tr = [] /\ R_scalar_direct_translation_cache tlb s.
Proof.
  intros cs tlb vm_priv eff asid pa base size mem Hrel Hcache Hactive Hcanon Hpriv Haccess
    Hmisa Hsxl Huser Hsse Hpbmt Hdirect Hperm.
  destruct (scalar_direct_cache_hit_facts tlb s asid va e Hcache Hdirect)
    as (Hin & Hmatch & Hshape & Hleaf & sent & Hentry & Hslot).
  destruct (scalar_sv39_cached_direct_hit_success_agrees bcfg cfg h s rom ram vm_access va access
    priv e sent Hrel Hactive Hcanon Hpriv Haccess Hmisa Hsxl Huser Hsse Hpbmt
    Hin Hentry Hslot Hmatch Hdirect Hshape Hleaf Hperm) as (Hsource & Hrelaxed & tr & Hrun & Htrace).
  split; [exact Hsource|]. split; [exact Hrelaxed|]. exists tr. auto.
Qed.
