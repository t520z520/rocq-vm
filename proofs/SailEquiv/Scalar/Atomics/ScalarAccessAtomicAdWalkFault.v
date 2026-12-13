(** * Atomic Sv39 faults when an aligned leaf is missing A/D bits *)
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
  Sv39EquivAdFault Sv39EquivVmHitFault Sv39EquivValidityRun Sv39EquivValidity Sv39EquivPtw
  Sv39EquivAtomicTlbHit ScalarAccessAtomicLeafWalkFault.

Import ListNotations Sv39Equiv Sv39EquivWalkRun Sv39EquivValidityRun Sv39EquivValidity Sv39EquivPtw.
Open Scope Z_scope.

Local Lemma scalar_atomic_tlb_miss_ad_fault base size asid vmid table vpn access priv
    vm_access mxr do_sum s ram (out : ST.PTW_Output 39) tr :
  sv39_atomic_permission_access vm_access access ->
  (pte_A (ST.PTW_Output_pte out) && match vm_access with
    | AccStore | AccAMO => pte_D (ST.PTW_Output_pte out)
    | _ => true
    end)%bool = false ->
  sail_run (registers_and_pte_reads base size)
    (Sail.pt_walk 39 vpn access priv mxr do_sum table 2 false ST.S_Stage tt)
    (s, ram) (Values.Ok (out, tt)) (s, ram) tr ->
  sail_run (registers_and_pte_reads base size)
    (Sail.translate_TLB_miss 39 asid vmid table vpn access priv mxr do_sum ST.S_Stage tt)
    (s, ram) (Values.Err (ST.PTW_PTE_Needs_Update tt, tt)) (s, ram) tr.
Proof.
  intros Haccess Hneed Hwalk.
  pose proof (sail_sv39_atomic_ad_check (ST.PTW_Output_pteAddr out)
    vm_access access (ST.PTW_Output_pte out) Haccess) as Hcheck.
  rewrite Hneed in Hcheck.
  unfold Sail.translate_TLB_miss.
  rewrite <- (app_nil_r tr).
  eapply sail_run_bind; [exact Hwalk|].
  destruct out; cbn beta iota zeta in *.
  cbn [ST.PTW_Output_pteAddr ST.PTW_Output_pte] in Hcheck.
  lazymatch goal with
  | |- sail_run _ (ST.Defs.bind ?update _) _ _ _ _ =>
    replace update with (ST.returnM (@Values.Err (option word64) ST.PTW_Error (ST.PTW_PTE_Needs_Update tt)))
      by (symmetry; exact Hcheck)
  end.
  constructor.
Qed.

Theorem scalar_atomic_ad_denial_walk_agrees cfg cs vm_priv vm_access base size va s ram
    level table txns leaf access priv :
  (level < 3)%nat ->
  sv39_permission_priv vm_priv priv ->
  sv39_atomic_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) = MachineWord.N_to_word 1 0 ->
  scalar_atomic_aligned_leaf_walk_reads cfg cs base size va s ram level table txns leaf ->
  pte_check_perm cs vm_priv vm_access (sv39_pte_with_ad leaf) = true ->
  (pte_A leaf && match vm_access with
     | AccStore | AccAMO => pte_D leaf
     | _ => true
     end)%bool = false ->
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    txns None (Some (page_fault_exc vm_access)) /\
  exists trace (out_at : bool -> ST.PTW_Output 39),
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
      sail_run (registers_and_pte_reads base size)
        (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
          (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
          table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
        (s, ram) (Values.Ok (out_at global, tt)) (s, ram) trace) /\
    ptw_read_txns base size trace = txns /\
    (forall global, ST.PTW_Output_pte (out_at global) = leaf).
Proof.
  intros Hlevel Hpriv Haccess Hsse Hpbmt Hreads.
  induction Hreads as [level table pte Hbus Hshape Hleaf Halign
     |level table pte next leaf Hbus Hshape Hleaf HA HD HU Htail IH]; intros Hallow Hmissing.
  - destruct Hbus as [Hpmp Hpma [tr [Hread Htrace]]].
    split.
    { apply PTW_LeafFault; try assumption. right.
      now rewrite sv39_pte_check_perm_factors_ad, Hallow, Hmissing. }
    rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
    pose proof (ScalarAccessAtomicCachedTranslationFault.sail_sv39_atomic_permission_eq_ignoring_ad
      cs priv vm_priv access vm_access pte Hpriv Haccess Hshape) as Hperm.
    rewrite Hallow in Hperm.
    destruct (sail_sv39_rec_leaf_success_from_permission base size va table level access priv
      cs s ram pte tr Hlevel Hsse Hpbmt Hshape Hleaf Halign Hperm Hread) as (out & Hrun & Hout).
    exists out, (sail_sv39_leaf_output level va table pte).
    split; [exact Hrun|]. split; [now rewrite Hout|reflexivity].
  - destruct Hbus as [Hpmp Hpma [tr [Hread Htrace]]].
    destruct (IH ltac:(lia) Hallow Hmissing)
      as (Hvm & tail_trace & tail_out & Htail_run & Htail_trace & Hfields).
    split.
    { rewrite sail_sv39_next_table_unsigned in Hvm. now apply PTW_NonLeafStep. }
    assert (Hvalid : vm_pte_valid pte = true).
    { unfold vm_pte_valid. now rewrite Hshape, Hleaf, HA, HD, HU. }
    assert (Hnonleaf : Sail.pte_is_non_leaf (flags_of pte) = true).
    { unfold flags_of. rewrite pte_leaf_eq in Hleaf by exact Hshape.
      now apply Bool.negb_false_iff in Hleaf. }
    rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
    destruct (sail_sv39_rec_nonleaf_run_global base size va table level access priv
      (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
      s ram pte tr tail_trace (fun global => Values.Ok (tail_out global, tt))
      ltac:(lia) Hsse Hpbmt Hvalid Hnonleaf Hread Htail_run) as (out & Hrun & Hout).
    exists out, (fun global => tail_out
      (global || @eq_vec 1 (Sail._get_PTE_Flags_G (flags_of pte)) ('b"1"))).
    split; [exact Hrun|]. split; [now rewrite Hout, Htrace, Htail_trace|].
    intro global. apply Hfields.
Qed.

Theorem scalar_sv39_atomic_ad_fault_from_direct_translation_cache bcfg cfg h s rom ram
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
  pte_check_perm cs eff vm_access (sv39_pte_with_ad leaf) = true ->
  (pte_A leaf && match vm_access with
     | AccStore | AccAMO => pte_D leaf
     | _ => true
     end)%bool = false ->
  translate_addr_direct cfg cs tlb vm_priv vm_access va walk (TransFault exc) /\
  scalar_address_exception exc (scalar_atomic_cached_page_fault_type vm_access) /\
  exists trace,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, mem)
      (Values.Err (ctx, tt)) (s, mem) trace /\
    ptw_read_txns base size trace = walk.
Proof.
  intros cs tlb vm_priv eff asid base size mem table exc ctx Hrel Hcache Hactive Hcanon Hpriv Haccess
    Hmisa Hsxl Huser Hsse Hpbmt Hlookup Hwalk Hallow Hmissing.
  set (fault := ST.PTW_PTE_Needs_Update tt).
  pose proof (R_hart_satp h s Hrel) as Hsatp.
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)) as Hstatus.
  destruct (scalar_atomic_ad_denial_walk_agrees cfg cs eff vm_access base size va s ram 2 table
    walk leaf access priv ltac:(lia) Hpriv Haccess Hsse Hpbmt Hwalk Hallow Hmissing)
    as (Hsource & twalk & out_at & Hwalk_run & Hwalk_trace & Hleaf).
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
  pose proof (scalar_atomic_tlb_miss_ad_fault base size asid (Sail.zeros' 14) table (va_vpn va)
    access priv vm_access (bv_bit (csr_mstatus cs) mstatus_MXR_bit)
    (bv_bit (csr_mstatus cs) mstatus_SUM_bit) s ram (out_at false) twalk Haccess
    ltac:(now rewrite Hleaf) (Hwalk_run false (ST.Defs.Zwf_guarded 2))) as Hmiss_run.
  pose proof (s_stage_translate_from_miss _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hlookup_run Hevent Hmiss_run) as Htranslate.
  pose proof (ScalarAccessAtomicCachedTranslationFault.scalar_atomic_cached_page_fault_context
    va vm_access access true Haccess) as Hctx.
  destruct (ScalarAccessAtomicCachedTranslationFault.sail_sv39_translateAddr_atomic_fault_from_translate
    cs eff base size va s ram access priv fault ctx _ Hactive Hcanon Hpriv Hsatp Hstatus
    Hmisa Hsxl Huser vm_access Haccess Htranslate Hctx) as (trace & Hrun & Htrace).
  exists trace. split.
  - exact (pte_read_run_embeds_into_scalar_board bcfg rom _ _ _ _ _ _ Hrun).
  - now rewrite Htrace, !ptw_read_txns_app, Hlookup_trace, Hevent_trace, Hwalk_trace.
Qed.
