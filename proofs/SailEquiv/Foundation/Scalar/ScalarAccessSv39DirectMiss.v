(** * Matched direct Sv39 page-walk success with separate TLB fill shapes *)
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
  SailPhysicalBus SailScalarPhysicalBus.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Import ListNotations Sv39Equiv Sv39EquivWalkRun.
Open Scope Z_scope.

(** [R_hart] deliberately abstracts the source TLB representation, so a Sail
    frame related after one source TLB update is related after another. *)
Local Lemma scalar_R_hart_tlb_value h tlb1 tlb2 s :
  R_hart (set_tlb h tlb1) s -> R_hart (set_tlb h tlb2) s.
Proof.
  intros H.
  destruct H as [Hpc Hx Hpriv Hmcs Hscs Hmx Hcnt Hci Hf Hfc Hpmp Hwait Hboundary].
  destruct Hboundary as [Hsbuf Htrigger Hevent Hlanding].
  constructor; simpl in *; try assumption; try reflexivity.
  constructor; simpl in *; assumption.
Qed.

(** A successful checked walk gives the same physical address in the exact
    direct TLB miss constructor and the canonical source relation. The two
    TLB update shapes are returned separately: canonical set insertion and
    direct slot fill. *)
Theorem scalar_sv39_walk_direct_miss_success_agrees bcfg cfg h s rom ram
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
  R_sv39_tlb_well_formed tlb s ->
  R_sv39_direct_tlb_slots tlb s ->
  R_sv39_direct_tlb_sources tlb s ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv eff priv ->
  sv39_permission_access vm_access access ->
  s_stage_tlb_misses s asid (Sail.zeros' 14) (va_vpn va) ->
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
    R_hart (set_tlb h relaxed_tlb) s' /\
    R_sv39_tlb_well_formed direct_tlb s' /\
    R_sv39_direct_tlb_slots direct_tlb s' /\
    R_sv39_direct_tlb_sources direct_tlb s' /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r s' = ST.register_lookup r s) /\
    (exists pte_addr, s' = Sv39EquivTlbFill.sail_sv39_tlb_fill_regs s asid (Sail.zeros' 14) (va_vpn va)
      (sail_sv39_leaf_ppn leaf_level va leaf_pte) leaf_pte pte_addr ST.PBMT_PMA
      (Z.of_nat leaf_level) (ptw_trace_global txns)).
Proof.
  intros cs tlb vm_priv eff table asid pa entry relaxed_tlb direct_tlb base size mem
    Hrel Hwf Hslots Hcovers Hactive Hcanon Hpriv Haccess Hmiss Hdirectmiss Hmisa Hsxl Huser Hsse Hpbmt Hreads.
  destruct (scalar_sv39_walk_success_agrees bcfg cfg h s rom ram vm_access va access priv
    txns leaf_level leaf_pte Hrel Hwf Hactive Hcanon Hpriv Haccess Hmiss Hmisa Hsxl
    Huser Hsse Hpbmt Hreads)
    as [Hrelaxed (s' & tr & pte_addr & global & Hfilled & Hglobal & Hrun & Hptw & Hbus & Hhart & _ & Hframe)].
  destruct (sv39_success_walk_entry_agrees cfg cs eff vm_access base size va s ram
    2%nat table txns leaf_level leaf_pte access priv ltac:(lia) Hpriv Haccess Hsse Hpbmt Hreads)
    as [Hwalk _].
  pose proof (sail_satp_ppn_eq (csr_satp cs)) as Hroot.
  unfold to_sail_word in Hroot. unfold table in Hwalk.
  rewrite Hroot in Hwalk.
  assert (Hdirect : translate_addr_direct cfg cs tlb vm_priv vm_access va txns
      (TransOk pa direct_tlb)).
  { unfold direct_tlb, entry, pa.
    eapply TransDirect_PtwOk.
    - exact Hactive.
    - exact Hcanon.
    - exact Hdirectmiss.
    - exact Hwalk. }
  destruct (sv39_success_walk_leaf_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hreads)
    as (Hlevel & Hshape & Hleaf & Hleaf_global).
  assert (Hg : pte_G leaf_pte = true -> global = true).
  { rewrite Hglobal. exact Hleaf_global. }
  assert (Hnat : Sv39EquivPtw.sv39_level_nat (level_of_nat leaf_level) = leaf_level)
    by (destruct leaf_level as [|[|[|n]]]; [reflexivity|reflexivity|reflexivity|lia]).
  destruct (scalar_direct_tlb_walk_fill_preserves_slots_and_validity
    s tlb asid (Sail.zeros' 14) va leaf_pte pte_addr (level_of_nat leaf_level) global
    Hslots Hwf Hshape Hleaf Hg) as [Hslot_post Hvalid_post].
  pose proof (scalar_direct_tlb_walk_fill_preserves_source_entries
    s tlb asid (Sail.zeros' 14) va leaf_pte pte_addr (level_of_nat leaf_level) global
    Hcovers Hshape Hleaf Hg) as Hcover_post.
  rewrite Hnat in Hslot_post, Hvalid_post, Hcover_post.
  subst s'. subst global.
  set (s' := Sv39EquivTlbFill.sail_sv39_tlb_fill_regs s asid (Sail.zeros' 14) (va_vpn va)
    (sail_sv39_leaf_ppn leaf_level va leaf_pte) leaf_pte pte_addr ST.PBMT_PMA
    (Z.of_nat leaf_level) (ptw_trace_global txns)) in *.
  split; [exact Hdirect|]. split; [exact Hrelaxed|].
  exists s', tr. split; [exact Hrun|]. split; [exact Hptw|]. split; [exact Hbus|].
  split.
  - eapply scalar_R_hart_tlb_value. exact Hhart.
  - split; [exact Hhart|]. split; [exact Hvalid_post|].
    split; [exact Hslot_post|]. split; [exact Hcover_post|].
    split; [exact Hframe|]. now exists pte_addr.
Qed.
