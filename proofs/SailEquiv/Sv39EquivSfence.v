From Stdlib Require Import List ZArith Bool.
From stdpp Require Import gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR FloatOps Hart Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv FenceEquiv PCBridge
  Sv39EquivPteRead Sv39EquivWalkRun Sv39EquivWalkBody Sv39EquivTranslateFault
  Sv39EquivTlbHit Sv39EquivTranslateHit Sv39EquivTlbInvariant Sv39EquivTlbMiss
  Sv39EquivTlbFlush Sv39EquivTlbFlushVa Sv39EquivTlbQuery
  Sv39EquivSfenceHandler Sv39EquivSfenceExec.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

(** Only a witness selected by both operands needs agreement on G.
    Address selection uses the witness's own ASID to isolate its VPN tag. *)
Definition sv39_sfence_global_compatible (tlb : TlbState) s asid addr : Prop :=
  forall slot e sent a,
    0 <= slot < 64 ->
    vec_access_dec (ST.register_lookup sail_tlb_reg s) slot = Some sent ->
    e ∈ tlb -> R_sv39_tlb_hit_entry e sent ->
    asid = Some a -> tlb_asid e = a ->
    (match addr with None => true | Some va => tlb_entry_matches_va e (tlb_asid e) va end) = true ->
    ST.TLB_Entry_global sent = pte_G (tlb_pte e).

Lemma sv39_sfence_filter_preserves_tlb asid addr tlb s :
  R_sv39_tlb_well_formed tlb s ->
  (forall va, addr = Some va -> sv39_va_canonical va = true) ->
  sv39_sfence_global_compatible tlb s asid addr ->
  R_sv39_tlb_well_formed (sfence_vma_filter addr asid tlb) (sail_sv39_flush_regs asid addr s).
Proof.
  intros Hwf Hcanonical Hcompatible. destruct addr as [va |].
  - apply sv39_flush_va_preserves_tlb; [now apply Hcanonical | exact Hwf |].
    intros slot e sent a Hbounds Hslot Hin Hentry Hasid Hsame Htag Hglob.
    rewrite <- (Hcompatible slot e sent a Hbounds Hslot Hin Hentry Hasid Hsame Htag).
    exact Hglob.
  - apply sv39_flush_all_va_preserves_tlb; [exact Hwf |].
    intros slot e sent a Hbounds Hslot Hin Hentry Hasid Hsame.
    exact (Hcompatible slot e sent a Hbounds Hslot Hin Hentry Hasid Hsame eq_refl).
Qed.

Lemma R_sv39_tlb_well_formed_put_pc tlb s pc :
  R_sv39_tlb_well_formed tlb s -> R_sv39_tlb_well_formed tlb (put_sail_pc s pc).
Proof.
  intros [Hrel Hwf]. split; intros slot sent Hbounds Hslot Hstage.
  - change (vec_access_dec (ST.register_lookup sail_tlb_reg (put_sail_pc s pc)) slot = Some sent)
      in Hslot.
    rewrite sail_pc_put_lookup_other in Hslot by discriminate.
    exact (Hrel slot sent Hbounds Hslot Hstage).
  - change (vec_access_dec (ST.register_lookup sail_tlb_reg (put_sail_pc s pc)) slot = Some sent)
      in Hslot.
    rewrite sail_pc_put_lookup_other in Hslot by discriminate.
    exact (Hwf slot sent Hbounds Hslot Hstage).
Qed.

Lemma sfence_run_no_pte_reads base size A (m : ST.M A) s v s' tr :
  sail_run sfence_handler m s v s' tr -> ptw_read_txns base size tr = [].
Proof.
  induction 1 as [|T oc k st value st' answer finish tr Hhandle Hrun IH]; [reflexivity |].
  destruct oc; cbn [sfence_handler] in Hhandle; try discriminate; exact IH.
Qed.

Lemma sv39_sfence_global_compatible_all_asids tlb s addr :
  sv39_sfence_global_compatible tlb s None addr.
Proof.
  intros slot e sent a Hbounds Hslot Hin Hentry Hbad. discriminate Hbad.
Qed.

(** Executing an ASID-specific SFENCE can expose the inherited-global
    mismatch in the occupied-slot relation after the instruction body. *)
Theorem sv39_execute_sfence_inherited_global_mismatch h s tlb rs1 rs2 slot e sent a :
  let addr := sfence_va_selector h rs1 in
  let asid := sfence_asid_selector h rs2 in
  let s' := sail_sv39_flush_regs asid addr s in
  R_hart h s ->
  (hart_priv h = PrivM \/
    (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TVM_bit = false)) ->
  asid = Some a ->
  (forall va, addr = Some va -> sv39_va_canonical va = true /\
    tlb_entry_matches_va e (tlb_asid e) va = true) ->
  0 <= slot < 64 ->
  vec_access_dec (ST.register_lookup sail_tlb_reg s) slot = Some sent ->
  e ∈ tlb ->
  R_sv39_tlb_hit_entry e sent ->
  tlb_asid e = a ->
  ST.TLB_Entry_global sent = true ->
  pte_G (tlb_pte e) = false ->
  exists tr, sail_run sfence_handler
    (Sail.execute (ST.SFENCE_VMA (ST.Regidx rs1, ST.Regidx rs2)))
    s Sail.RETIRE_SUCCESS s' tr /\
    ~ R_sv39_tlb (sfence_vma_filter addr asid tlb) s'.
Proof.
  intros addr asid s' Hhart Hpriv Hasid Haddr Hbounds Hslot Hin Hentry Hsame Hglobal Hlocal.
  destruct (sail_sv39_flush_sfence_handler_run asid addr s) as [tflush Hflush].
  destruct (sail_execute_sfence_vma_from_flush h s s' rs1 rs2 tflush Hhart Hpriv Hflush)
    as [tr Hrun].
  exists tr. split; [exact Hrun |].
  unfold s'. rewrite Hasid. destruct addr as [va |].
  - destruct (Haddr va eq_refl) as [Hcanonical Htag].
    exact (sv39_flush_va_inherited_global_breaks_relation tlb s slot e sent a va
      Hcanonical Hbounds Hslot Hin Hentry Hsame Htag Hglobal Hlocal).
  - exact (sv39_flush_all_va_inherited_global_breaks_relation tlb s slot e sent a
      Hbounds Hslot Hin Hentry Hsame Hglobal Hlocal).
Qed.

Lemma sv39_sfence_all_filter_empty (tlb : TlbState) :
  sfence_vma_filter None None tlb = ∅.
Proof.
  unfold sfence_vma_filter.
  apply set_eq. intro e. rewrite elem_of_filter, elem_of_empty.
  cbn. tauto.
Qed.

Lemma sv39_sfence_all_establishes_empty s :
  R_sv39_tlb_well_formed (∅ : TlbState) (sail_sv39_flush_regs None None s).
Proof.
  assert (Hnone : forall slot sent,
    0 <= slot < 64 ->
    vec_access_dec (ST.register_lookup sail_tlb_reg
      (sail_sv39_flush_regs None None s)) slot = Some sent ->
    ST.TLB_Entry_stage sent = ST.S_Stage -> False).
  { intros slot sent Hbounds Hslot Hstage.
    destruct (sail_sv39_flush_survivor None None s slot sent Hbounds Hslot) as [_ Hkeep].
    unfold Sail.flush_TLB_Entry in Hkeep. rewrite Hstage in Hkeep. discriminate. }
  split; intros slot sent Hbounds Hslot Hstage; exfalso;
    exact (Hnone slot sent Hbounds Hslot Hstage).
Qed.

Lemma sv39_empty_related_tlb_misses s asid vmid va :
  R_sv39_tlb_well_formed (∅ : TlbState) s ->
  s_stage_tlb_misses s asid vmid (va_vpn va).
Proof.
  intros [Hrel _].
  eapply (sail_sv39_related_tlb_misses_from_no_match s ∅ asid vmid va).
  - exact Hrel.
  - intros e Hin. now rewrite elem_of_empty in Hin.
  - intros e sent Hslot Hin. now rewrite elem_of_empty in Hin.
Qed.

Section SfenceStep.
Context `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64).

(** The actual Sail instruction body and the RocqVM SFENCE step install
    related TLB states. The frame theorem also relates the hart states
    after the explicit PC advance at the instruction-body boundary. *)
Theorem sv39_sfence_vma_step_agrees h s txns len raw tlb1 ic1 rs1 rs2 :
  let pc' := bv_add_Z (hart_pc h) len in
  let addr := sfence_va_selector h rs1 in
  let asid := sfence_asid_selector h rs2 in
  let tlb2 := sfence_vma_filter addr asid tlb1 in
  let s' := sail_sv39_flush_regs asid addr s in
  R_hart h s ->
  R_sv39_tlb_well_formed tlb1 s ->
  (forall va, addr = Some va -> sv39_va_canonical va = true) ->
  sv39_sfence_global_compatible tlb1 s asid addr ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (I_SFenceVMA rs1 rs2)) tlb1 ic1) ->
  (hart_priv h = PrivM \/
    (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TVM_bit = false)) ->
  hart_sbuf h = [] ->
  hart_step cfg irqs mtime h (HBus txns)
    (retire_to (set_icache (set_tlb h tlb2) ic1) pc') /\
  R_hart (set_icache (set_tlb (set_pc h pc') tlb2) ic1) (put_sail_pc s' pc') /\
  R_sv39_tlb_well_formed tlb2 (put_sail_pc s' pc') /\
  exists tr, sail_run sfence_handler
    (Sail.execute (ST.SFENCE_VMA (ST.Regidx rs1, ST.Regidx rs2)))
    s Sail.RETIRE_SUCCESS s' tr /\ forall base size, ptw_read_txns base size tr = [].
Proof.
  intros pc' addr asid tlb2 s' Hhart Hwf Hcanonical Hcompatible Hwait Hsel Hfetch Hpriv Hsbuf.
  destruct (sail_sv39_flush_sfence_handler_run asid addr s) as [tflush Hflush].
  destruct (sail_execute_sfence_vma_from_flush h s s' rs1 rs2 tflush Hhart Hpriv Hflush)
    as [tr Hrun].
  destruct (sfencevma_body_equiv_R_hart cfg irqs mtime h s s' tr txns len raw tlb1 ic1 rs1 rs2
    Hhart Hwait Hsel Hfetch Hpriv Hsbuf Hrun) as [Hstep Hhart'].
  split; [exact Hstep |]. split; [exact Hhart' |]. split.
  - apply R_sv39_tlb_well_formed_put_pc.
    exact (sv39_sfence_filter_preserves_tlb asid addr tlb1 s Hwf Hcanonical Hcompatible).
  - exists tr. split; [exact Hrun |]. intros base size. exact (sfence_run_no_pte_reads base size _ _ _ _ _ _ Hrun).
Qed.

(** Privilege denial preserves the Sail body state and corresponds to
    RocqVM's illegal-instruction step with the fetched instruction bits. *)
Theorem sv39_sfence_vma_denied_step_agrees h s txns len raw tlb1 ic1 rs1 rs2 :
  R_hart h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (I_SFenceVMA rs1 rs2)) tlb1 ic1) ->
  (hart_priv h = PrivU \/
    (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TVM_bit = true)) ->
  hart_step cfg irqs mtime h (HBus txns)
    (apply_trap (set_icache (set_tlb h tlb1) ic1) false
      (exception_code ExcIllegalInstr) (zext64 raw)) /\
  exists tr, sail_run sfence_handler
    (Sail.execute (ST.SFENCE_VMA (ST.Regidx rs1, ST.Regidx rs2)))
    s (ST.Illegal_Instruction tt) s tr /\
    forall base size, ptw_read_txns base size tr = [].
Proof.
  intros Hhart Hwait Hsel Hfetch Hpriv. split.
  - eapply Step_SFenceVMAFault; eassumption.
  - destruct (sail_execute_sfence_vma_privilege_denied h s rs1 rs2 Hhart Hpriv)
      as [tr Hrun].
    exists tr. split; [exact Hrun |]. intros base size. exact (sfence_run_no_pte_reads base size _ _ _ _ _ _ Hrun).
Qed.

(** With both register indices equal to x0, the actual instruction establishes
    an empty related S-stage TLB regardless of its initial contents. *)
Theorem sv39_sfence_vma_all_step_agrees h s txns len raw tlb1 ic1 :
  let z := Z_to_bv 5 0 in
  let pc' := bv_add_Z (hart_pc h) len in
  let flushed := sail_sv39_flush_regs None None s in
  R_hart h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (I_SFenceVMA z z)) tlb1 ic1) ->
  (hart_priv h = PrivM \/
    (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TVM_bit = false)) ->
  hart_sbuf h = [] ->
  hart_step cfg irqs mtime h (HBus txns)
    (retire_to (set_icache (set_tlb h ∅) ic1) pc') /\
  R_hart (set_icache (set_tlb (set_pc h pc') ∅) ic1) (put_sail_pc flushed pc') /\
  R_sv39_tlb_well_formed (∅ : TlbState) (put_sail_pc flushed pc') /\
  exists tr, sail_run sfence_handler
    (Sail.execute (ST.SFENCE_VMA (ST.Regidx z, ST.Regidx z)))
    s Sail.RETIRE_SUCCESS flushed tr /\ forall base size, ptw_read_txns base size tr = [].
Proof.
  intros z pc' flushed Hhart Hwait Hsel Hfetch Hpriv Hsbuf.
  destruct (sail_sv39_flush_sfence_handler_run None None s) as [tflush Hflush].
  destruct (sail_execute_sfence_vma_from_flush h s flushed z z tflush Hhart Hpriv Hflush)
    as [tr Hrun].
  destruct (sfencevma_body_equiv_R_hart cfg irqs mtime h s flushed tr txns len raw
    tlb1 ic1 z z Hhart Hwait Hsel Hfetch Hpriv Hsbuf Hrun) as [Hstep Hhart'].
  change (hart_step cfg irqs mtime h (HBus txns)
    (retire_to (set_icache (set_tlb h (sfence_vma_filter None None tlb1)) ic1) pc')) in Hstep.
  change (R_hart (set_icache (set_tlb (set_pc h pc') (sfence_vma_filter None None tlb1)) ic1)
    (put_sail_pc flushed pc')) in Hhart'.
  rewrite sv39_sfence_all_filter_empty in Hstep, Hhart'.
  split; [exact Hstep |]. split; [exact Hhart' |]. split.
  - apply R_sv39_tlb_well_formed_put_pc. apply sv39_sfence_all_establishes_empty.
  - exists tr. split; [exact Hrun |]. intros base size.
    exact (sfence_run_no_pte_reads base size _ _ _ _ _ _ Hrun).
Qed.

(** After full invalidation, one successful translation walks and refills the
    TLB. An immediate identical query returns the same address from the fill. *)
Theorem sv39_sfence_vma_all_then_translate_twice h s fence_txns len raw tlb1 ic1
    vm_access base size va ram access priv ptw_txns leaf_level leaf_pte :
  let z := Z_to_bv 5 0 in
  let pc' := bv_add_Z (hart_pc h) len in
  let flushed := sail_sv39_flush_regs None None s in
  let post := put_sail_pc flushed pc' in
  let cs := hart_csr h in
  let vm_priv := hart_priv h in
  let eff := effective_priv cs vm_priv vm_access in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  let pa := pte_compose_paddr (level_of_nat leaf_level) leaf_pte va in
  let new_tlb := {[mkTlbEntry (satp_asid (csr_satp cs)) (va_vpn va)
    (level_of_nat leaf_level) leaf_pte]} in
  R_hart h s ->
  hart_wait h = false ->
  select_pending_interrupt cs vm_priv irqs mtime = None ->
  fetch_instr cfg h fence_txns (FetchOk len raw (Some (I_SFenceVMA z z)) tlb1 ic1) ->
  (vm_priv = PrivM \/
    (vm_priv = PrivS /\ bv_bit (csr_mstatus cs) mstatus_TVM_bit = false)) ->
  hart_sbuf h = [] ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv eff priv ->
  sv39_permission_access vm_access access ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) post = csr_satp cs ->
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) post = csr_mstatus cs ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) post))
    (MachineWord.N_to_word 1 1) = true ->
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) post) =
    MachineWord.N_to_word 2 2 ->
  (priv = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) post) =
      MachineWord.N_to_word 1 0) ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) post) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) post) =
    MachineWord.N_to_word 1 0 ->
  sv39_success_walk_reads cfg cs eff vm_access base size va post ram
    2 table ptw_txns leaf_level leaf_pte ->
  hart_step cfg irqs mtime h (HBus fence_txns)
    (retire_to (set_icache (set_tlb h ∅) ic1) pc') /\
  translate_addr cfg cs ∅ vm_priv vm_access va ptw_txns (TransOk pa new_tlb) /\
  translate_addr cfg cs new_tlb vm_priv vm_access va [] (TransOk pa new_tlb) /\
  exists tr_fence tr_miss tr_hit final,
    let query := Sail.translateAddr (ST.Virtaddr va) access priv in
    let response := Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt) in
    sail_run sfence_handler (Sail.execute (ST.SFENCE_VMA (ST.Regidx z, ST.Regidx z)))
      s Sail.RETIRE_SUCCESS flushed tr_fence /\
    sail_run (registers_and_pte_reads base size) query (post, ram) response
      (final, ram) tr_miss /\
    sail_run (registers_and_pte_reads base size) query (final, ram) response
      (final, ram) tr_hit /\
    ptw_read_txns base size tr_fence = [] /\
    ptw_read_txns base size tr_miss = ptw_txns /\
    ptw_read_txns base size tr_hit = [] /\
    R_sv39_tlb_well_formed new_tlb final.
Proof.
  intros z pc' flushed post cs vm_priv eff table pa new_tlb Hhart Hwait Hsel Hfetch
    Hpriv Hsbuf Hactive Hcanon Heff Haccess Hsatp Hstatus Hmisa Hsxl Huser Hsse Hpbmt Hreads.
  destruct (sv39_sfence_vma_all_step_agrees h s fence_txns len raw tlb1 ic1
    Hhart Hwait Hsel Hfetch Hpriv Hsbuf) as [Hstep [_ [Hempty [tr_fence [Hfence Htrace]]]]].
  pose proof (sv39_empty_related_tlb_misses post (satp_asid (csr_satp cs))
    (Sail.zeros' 14) va Hempty) as Hmiss.
  pose proof (sv39_translate_miss_then_repeat_agrees cfg cs ∅ vm_priv vm_access
    base size va post ram access priv ptw_txns leaf_level leaf_pte
    Hempty Hactive Hcanon Heff Haccess Hsatp Hstatus Hmiss Hmisa Hsxl Huser Hsse Hpbmt Hreads)
    as Hpaired.
  cbv zeta in Hpaired.
  assert (Hunion : new_tlb ∪ ∅ = new_tlb).
  { apply set_eq. intro e. rewrite elem_of_union, elem_of_empty. tauto. }
  unfold new_tlb in Hunion. rewrite Hunion in Hpaired.
  destruct Hpaired as [Hvm_miss [Hvm_hit Hsail]].
  destruct Hsail as (tr_miss & tr_hit & final & Hrun_miss & Hrun_hit & Htrace_miss & Htrace_hit & Hwf).
  split; [exact Hstep |]. split; [exact Hvm_miss |]. split; [exact Hvm_hit |].
  exists tr_fence, tr_miss, tr_hit, final.
  split; [exact Hfence |]. split; [exact Hrun_miss |]. split; [exact Hrun_hit |].
  split; [apply Htrace |]. split; [exact Htrace_miss |].
  split; [exact Htrace_hit | exact Hwf].
Qed.

End SfenceStep.
