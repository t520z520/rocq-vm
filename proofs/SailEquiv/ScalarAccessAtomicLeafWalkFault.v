(** * Atomic Sv39 faults at aligned page-table leaves *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv MachineRegisterEquiv
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessDirectTlbLookup ScalarAccessDirectTranslationCache
  ScalarAccessAtomicCachedTranslationFault ScalarAccessOrdinaryTrapHandler
  Sv39Equiv Sv39EquivAtomicPermission Sv39EquivWalkBody Sv39EquivWalkRun
  Sv39EquivTranslateFault Sv39EquivPteRead Sv39TranslateWrapper
  Sv39EquivAdFault Sv39EquivVmHitFault Sv39EquivValidityRun Sv39EquivValidity Sv39EquivPtw.

Import ListNotations Sv39Equiv Sv39EquivWalkRun Sv39EquivValidityRun Sv39EquivValidity Sv39EquivPtw.
Open Scope Z_scope.

(** Pair each PTE read with Sail, retaining the terminal leaf after descending
    through well-formed nonleaf PTEs. The leaf permission is classified
    separately, so the same witness supports permission and A/D faults. *)
Inductive scalar_atomic_aligned_leaf_walk_reads cfg cs base size va s ram :
    nat -> mword 44 -> list BusTxn -> word64 -> Prop :=
| ScalarAtomicAlignedLeaf level table pte :
    sv39_paired_pte_read cfg cs base size va s ram level table pte ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = true ->
    pte_superpage_aligned (level_of_nat level) pte = true ->
    scalar_atomic_aligned_leaf_walk_reads cfg cs base size va s ram level table
      [(BusLoad (sv39_walk_pte_address va level table) W8 RPTW, BusOk pte)] pte
| ScalarAtomicAlignedLeafNext level table pte next leaf :
    sv39_paired_pte_read cfg cs base size va s ram (S level) table pte ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = false ->
    pte_A pte = false -> pte_D pte = false -> pte_U pte = false ->
    scalar_atomic_aligned_leaf_walk_reads cfg cs base size va s ram level
      (sail_sv39_next_table pte) next leaf ->
    scalar_atomic_aligned_leaf_walk_reads cfg cs base size va s ram (S level) table
      ((BusLoad (sv39_walk_pte_address va (S level) table) W8 RPTW, BusOk pte) :: next) leaf.

Theorem scalar_atomic_permission_denial_walk_agrees cfg cs vm_priv vm_access base size va s ram
    level table txns leaf access priv :
  (level < 3)%nat ->
  sv39_permission_priv vm_priv priv ->
  sv39_atomic_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) = MachineWord.N_to_word 1 0 ->
  scalar_atomic_aligned_leaf_walk_reads cfg cs base size va s ram level table txns leaf ->
  pte_check_perm cs vm_priv vm_access (sv39_pte_with_ad leaf) = false ->
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    txns None (Some (page_fault_exc vm_access)) /\
  exists trace,
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
      sail_run (registers_and_pte_reads base size)
        (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
          (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
          table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
        (s, ram) (Values.Err (ST.PTW_No_Permission tt, tt)) (s, ram) trace) /\
    ptw_read_txns base size trace = txns.
Proof.
  intros Hlevel Hpriv Haccess Hsse Hpbmt Hreads.
  induction Hreads as [level table pte Hbus Hshape Hleaf Halign
     |level table pte next leaf Hbus Hshape Hleaf HA HD HU Htail IH]; intro Hdeny.
  - destruct Hbus as [Hpmp Hpma [tr [Hread Htrace]]].
    split.
    { apply PTW_LeafFault; try assumption. right.
      now rewrite sv39_pte_check_perm_factors_ad, Hdeny. }
    rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
    pose proof (ScalarAccessAtomicCachedTranslationFault.sail_sv39_atomic_permission_eq_ignoring_ad
      cs priv vm_priv access vm_access pte Hpriv Haccess Hshape) as Hperm.
    rewrite Hdeny in Hperm.
    destruct (sail_sv39_rec_permission_rejected base size va table level access priv
      cs s ram pte tr Hlevel Hsse Hpbmt Hshape Hleaf Halign Hperm Hread)
      as (out & Hrun & Hout).
    exists out. split; [exact Hrun|now rewrite Hout].
  - destruct Hbus as [Hpmp Hpma [tr [Hread Htrace]]].
    destruct (IH ltac:(lia) Hdeny) as (Hvm & tail_trace & Htail_run & Htail_trace).
    split.
    { rewrite sail_sv39_next_table_unsigned in Hvm. now apply PTW_NonLeafStep. }
    assert (Hvalid : vm_pte_valid pte = true).
    { unfold vm_pte_valid. now rewrite Hshape, Hleaf, HA, HD, HU. }
    assert (Hnonleaf : Sail.pte_is_non_leaf (flags_of pte) = true).
    { unfold flags_of. rewrite pte_leaf_eq in Hleaf by exact Hshape.
      now apply Bool.negb_false_iff in Hleaf. }
    rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
    destruct (sail_sv39_rec_nonleaf_run base size va table level access priv
      (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
      s ram pte tr tail_trace (Values.Err (ST.PTW_No_Permission tt, tt))
      ltac:(lia) Hsse Hpbmt Hvalid Hnonleaf Hread Htail_run) as (out & Hrun & Hout).
    exists out. split; [exact Hrun|]. now rewrite Hout, Htrace, Htail_trace.
Qed.

Theorem scalar_sv39_atomic_permission_fault_from_direct_translation_cache bcfg cfg h s rom ram
    vm_access va access priv walk leaf :
  let cs := hart_csr h in
  let tlb := hart_tlb h in
  let vm_priv := hart_priv h in
  let eff := effective_priv cs vm_priv vm_access in
  let asid := satp_asid (csr_satp cs) in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  let exc := page_fault_exc vm_access in
  let ctx := scalar_address_exception_context (scalar_atomic_cached_page_fault_type vm_access) va in
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv eff priv ->
  sv39_atomic_permission_access vm_access access ->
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
  tlb_direct_lookup tlb asid va = None ->
  scalar_atomic_aligned_leaf_walk_reads cfg cs base size va s ram 2 table walk leaf ->
  pte_check_perm cs eff vm_access (sv39_pte_with_ad leaf) = false ->
  translate_addr_direct cfg cs tlb vm_priv vm_access va walk (TransFault exc) /\
  scalar_address_exception exc (scalar_atomic_cached_page_fault_type vm_access) /\
  exists trace,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, mem)
      (Values.Err (ctx, tt)) (s, mem) trace /\
    ptw_read_txns base size trace = walk.
Proof.
  intros cs tlb vm_priv eff asid base size mem table exc ctx Hrel Hcache Hactive Hcanon Hpriv Haccess
    Hmisa Hsxl Huser Hsse Hpbmt Hlookup Hwalk Hdeny.
  set (fault := ST.PTW_No_Permission tt).
  pose proof (R_hart_satp h s Hrel) as Hsatp.
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)) as Hstatus.
  destruct (scalar_atomic_permission_denial_walk_agrees cfg cs eff vm_access base size va s ram 2 table
    walk leaf access priv ltac:(lia) Hpriv Haccess Hsse Hpbmt Hwalk Hdeny)
    as (Hsource & twalk & Hwalk_run & Hwalk_trace).
  split.
  { apply TransDirect_PtwFault; [exact Hactive | exact Hcanon | exact Hlookup |].
    pose proof (sail_satp_ppn_eq (csr_satp cs)) as Hppn.
    unfold to_sail_word in Hppn. unfold table in Hsource.
    now rewrite Hppn in Hsource. }
  split; [destruct vm_access; constructor|].
  destruct Hcache as [_ Hslots Hcovers Hunique Hpure].
  pose proof (proj1 (scalar_direct_tlb_miss_iff_sail_miss tlb s asid va
    Hslots Hcovers Hunique Hpure) Hlookup) as Hmiss.
  destruct (s_stage_tlb_misses_run base size s ram asid (Sail.zeros' 14) (va_vpn va) Hmiss)
    as (tlookup & Hlookup_run & Hlookup_trace).
  destruct (s_stage_miss_event_run base size s ram) as (tevent & Hevent & Hevent_trace).
  pose proof (sail_translate_tlb_miss_sv39_fault base size asid (Sail.zeros' 14) table (va_vpn va)
    access priv (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
    s ram fault twalk (Hwalk_run false (ST.Defs.Zwf_guarded 2))) as Hmiss_run.
  pose proof (s_stage_translate_from_miss _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hlookup_run Hevent Hmiss_run) as Htranslate.
  pose proof (ScalarAccessAtomicCachedTranslationFault.scalar_atomic_cached_page_fault_context
    va vm_access access false Haccess) as Hctx.
  destruct (ScalarAccessAtomicCachedTranslationFault.sail_sv39_translateAddr_atomic_fault_from_translate
    cs eff base size va s ram access priv fault ctx _ Hactive Hcanon Hpriv Hsatp Hstatus
    Hmisa Hsxl Huser vm_access Haccess Htranslate Hctx) as (trace & Hrun & Htrace).
  exists trace. split.
  - exact (pte_read_run_embeds_into_scalar_board bcfg rom _ _ _ _ _ _ Hrun).
  - now rewrite Htrace, !ptw_read_txns_app, Hlookup_trace, Hevent_trace, Hwalk_trace.
Qed.
