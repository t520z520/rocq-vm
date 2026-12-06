(** * Direct-mapped hart steps refine relaxed TLB steps *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import DirectRelaxedFetch DirectRelaxedScalar.

Local Lemma set_tlb_own h : set_tlb h (hart_tlb h) = h.
Proof. destruct h; reflexivity. Qed.

Local Lemma sfence_filter_monotone va asid exact_cache relaxed_cache :
  exact_cache ⊆ relaxed_cache ->
  sfence_vma_filter va asid exact_cache ⊆ sfence_vma_filter va asid relaxed_cache.
Proof.
  unfold sfence_vma_filter. intros Hsubset entry Hin.
  apply elem_of_filter in Hin as [Hkeep Hentry].
  apply elem_of_filter. split; [exact Hkeep|now apply Hsubset].
Qed.

Local Ltac relax_fetch :=
  match goal with
  | Hfetch : fetch_instr_using translate_addr_direct ?cfg ?h ?trace ?result |- _ =>
      let reflexive_subset := fresh "Hinitial_cache_subset" in
      assert (reflexive_subset : hart_tlb h ⊆ hart_tlb h) by reflexivity;
      let cache := fresh "relaxed_fetch_cache" in
      let Hrelaxed := fresh "Hrelaxed_fetch" in
      let Hsubset := fresh "Hfetch_subset" in
      destruct (direct_fetch_in_relaxed_cache cfg h (hart_tlb h) trace result reflexive_subset Hfetch)
        as [cache [Hrelaxed Hsubset]];
      rewrite set_tlb_own in Hrelaxed
  end.

Local Ltac relax_data Hsubset :=
  first
    [ match goal with
      | Hdata : load_scalar_using translate_addr_direct _ _ _ _ _ _ _ _ _ |- _ =>
          let Hrelaxed := fresh "Hrelaxed_load" in
          let Hafter := fresh "Hdata_subset" in
          destruct (direct_load_scalar_in_relaxed_cache _ _ _ _ _ _ _ _ _ _ Hsubset Hdata)
            as [? [Hrelaxed Hafter]];
          cbn [load_result_with_tlb load_result_tlb] in Hrelaxed, Hafter
      end
    | match goal with
      | Hdata : store_scalar_using translate_addr_direct _ _ _ _ _ _ _ _ _ _ |- _ =>
          let Hrelaxed := fresh "Hrelaxed_store" in
          let Hafter := fresh "Hdata_subset" in
          destruct (direct_store_scalar_in_relaxed_cache _ _ _ _ _ _ _ _ _ _ _ Hsubset Hdata)
            as [? [Hrelaxed Hafter]];
          cbn [store_result_with_tlb store_result_tlb] in Hrelaxed, Hafter
      end
    | match goal with
      | Hdata : translate_addr_direct _ _ _ _ _ _ _ (TransOk _ _) |- _ =>
          let Hrelaxed := fresh "Hrelaxed_translation" in
          let Hafter := fresh "Hdata_subset" in
          destruct (direct_translation_in_relaxed_cache _ _ _ _ _ _ _ _ _ Hsubset Hdata)
            as [? [Hrelaxed Hafter]]
      end ].

Local Ltac expose_tlb_state :=
  repeat match goal with x := _ |- _ => try unfold x in *; clear x end;
  try unfold apply_trap;
  try unfold enter_wfi;
  try unfold write_xreg;
  try unfold retire_to;
  try unfold retire_csr_to;
  cbn [apply_trap enter_wfi tick_waiting_hart retire_to retire_csr_to
    write_xreg write_freg set_pc set_csr set_wait set_tlb set_icache set_sbuf set_reservation
    hart_pc hart_csr hart_priv hart_tlb hart_sbuf hart_xregs hart_fregs hart_reservation
    hart_wait hart_icache];
  repeat match goal with
  | |- context [take_trap ?cs ?p ?pc ?irq ?code ?va] =>
      destruct (take_trap cs p pc irq code va) as [[? ?] ?] eqn:?
  | |- context [exec_mret ?cs] => destruct (exec_mret cs) as [[? ?] ?] eqn:?
  | |- context [exec_sret ?cs] => destruct (exec_sret cs) as [[? ?] ?] eqn:?
  | |- context [cfg_wfi_is_nop ?cfg] => destruct (cfg_wfi_is_nop cfg) eqn:?
  | |- context [if bool_decide (bv_unsigned ?r = 0%Z) then _ else _] =>
      destruct (bool_decide (bv_unsigned r = 0%Z)) eqn:?
  end;
  cbn [apply_trap enter_wfi tick_waiting_hart retire_to retire_csr_to
    write_xreg write_freg set_pc set_csr set_wait set_tlb set_icache set_sbuf set_reservation
    hart_pc hart_csr hart_priv hart_tlb hart_sbuf hart_xregs hart_fregs hart_reservation
    hart_wait hart_icache].

Local Ltac relax_step step Hsubset :=
  let Hincl := type of Hsubset in
  lazymatch Hincl with
  | _ ⊆ ?cache =>
      exists cache; split;
      [ match goal with
        | |- hart_step_using translate_addr ?E ?emit ?cfg ?irqs ?mtime ?h ?event ?target =>
            let after := fresh "after" in
            evar (after : HartState);
            assert (Hrelaxed_step : hart_step_using translate_addr E emit cfg irqs mtime h event after)
              by (eapply step; eassumption);
            replace target with after;
            [exact Hrelaxed_step|unfold after; expose_tlb_state; reflexivity]
        end
      | expose_tlb_state; exact Hsubset ]
  end.

Theorem direct_hart_step_in_relaxed_cache `{FloatOps} E emit cfg irqs mtime h event h' :
  hart_step_using translate_addr_direct E emit cfg irqs mtime h event h' ->
  exists cache,
    hart_step_using translate_addr E emit cfg irqs mtime h event (set_tlb h' cache) /\
    hart_tlb h' ⊆ cache.
Proof.
  intros Hstep. destruct Hstep.
  - eexists; split; [rewrite set_tlb_own; eapply (@StepUsing_SbufDrain _ translate_addr E emit); eassumption|reflexivity].
  - eexists; split; [rewrite set_tlb_own; eapply (@StepUsing_TlbEvict _ translate_addr E emit); eassumption|reflexivity].
  - eexists; split; [rewrite set_tlb_own; eapply (@StepUsing_ICacheEvict _ translate_addr E emit); eassumption|reflexivity].
  - eexists; split; [rewrite set_tlb_own; eapply (@StepUsing_Interrupt _ translate_addr E emit); eassumption|reflexivity].
  - eexists; split; [rewrite set_tlb_own; eapply (@StepUsing_WfiWait _ translate_addr E emit); eassumption|reflexivity].
  - relax_fetch. relax_step (@StepUsing_FetchFault _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_step (@StepUsing_IllegalInstr _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_step (@StepUsing_UpperImm _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_step (@StepUsing_Jump _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_step (@StepUsing_Branch _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_step (@StepUsing_IntALU _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_data Hfetch_subset. relax_step (@StepUsing_Load _ translate_addr E emit) Hdata_subset.
  - relax_fetch. relax_data Hfetch_subset. relax_step (@StepUsing_LoadFault _ translate_addr E emit) Hdata_subset.
  - relax_fetch. relax_data Hfetch_subset. relax_step (@StepUsing_Store _ translate_addr E emit) Hdata_subset.
  - relax_fetch. relax_data Hfetch_subset. relax_step (@StepUsing_StoreFault _ translate_addr E emit) Hdata_subset.
  - relax_fetch. relax_data Hfetch_subset. relax_step (@StepUsing_LR _ translate_addr E emit) Hdata_subset.
  - relax_fetch. relax_data Hfetch_subset. relax_step (@StepUsing_SC_Success _ translate_addr E emit) Hdata_subset.
  - relax_fetch. relax_data Hfetch_subset. relax_step (@StepUsing_SC_Fail _ translate_addr E emit) Hdata_subset.
  - relax_fetch. relax_data Hfetch_subset. relax_step (@StepUsing_AMO _ translate_addr E emit) Hdata_subset.
  - relax_fetch. relax_step (@StepUsing_AtomicMisaligned _ translate_addr E emit) Hfetch_subset.
  - relax_fetch.
    match goal with Hfault : (_ /\ _) \/ (exists _, _ /\ _) |- _ =>
      destruct Hfault as [[Htranslation ->] | (pa & Htranslation & Hprotection & Hexception)]
    end.
    + pose proof (direct_translation_in_relaxed_cache _ _ _ _ _ _ _ _ _
        Hfetch_subset Htranslation) as Hrelaxed_translation.
      assert (Hrelaxed_fault :
        (translate_addr cfg (hart_csr h) relaxed_fetch_cache (hart_priv h) acc va txns2
          (TransFault exc) /\ relaxed_fetch_cache = relaxed_fetch_cache) \/
        (exists pa, translate_addr cfg (hart_csr h) relaxed_fetch_cache (hart_priv h)
          acc va txns2 (TransOk pa relaxed_fetch_cache) /\
          (pmp_check (csr_pmp (hart_csr h)) eff pa w acc = false \/
            pma_check_access cfg pa w acc is_lrsc false = None) /\ exc = access_fault_exc acc))
        by (left; split; [exact Hrelaxed_translation|reflexivity]).
      relax_step (@StepUsing_AtomicTransOrProtFault _ translate_addr E emit) Hfetch_subset.
    + relax_data Hfetch_subset.
      (* Reassemble the checked-protection branch at the selected PA. *)
      match goal with
      | Hrelaxed : translate_addr _ _ _ _ _ _ _ (TransOk pa ?cache) |- _ =>
          assert (Hrelaxed_fault :
            (translate_addr cfg (hart_csr h) relaxed_fetch_cache (hart_priv h) acc va txns2
               (TransFault exc) /\ cache = relaxed_fetch_cache) \/
            (exists addr, translate_addr cfg (hart_csr h) relaxed_fetch_cache (hart_priv h)
              acc va txns2 (TransOk addr cache) /\
              (pmp_check (csr_pmp (hart_csr h)) eff addr w acc = false \/
                pma_check_access cfg addr w acc is_lrsc false = None) /\ exc = access_fault_exc acc))
            by (right; exists pa; auto)
      end.
      relax_step (@StepUsing_AtomicTransOrProtFault _ translate_addr E emit) Hdata_subset.
  - relax_fetch. relax_data Hfetch_subset. relax_step (@StepUsing_AtomicBusFault _ translate_addr E emit) Hdata_subset.
  - relax_fetch. relax_step (@StepUsing_FP_Disabled _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_data Hfetch_subset. relax_step (@StepUsing_FP_Load _ translate_addr E emit) Hdata_subset.
  - relax_fetch. relax_data Hfetch_subset. relax_step (@StepUsing_FP_LoadFault _ translate_addr E emit) Hdata_subset.
  - relax_fetch. relax_data Hfetch_subset. relax_step (@StepUsing_FP_Store _ translate_addr E emit) Hdata_subset.
  - relax_fetch. relax_data Hfetch_subset. relax_step (@StepUsing_FP_StoreFault _ translate_addr E emit) Hdata_subset.
  - relax_fetch. relax_step (@StepUsing_FP_WriteFreg _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_step (@StepUsing_FP_WriteXreg _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_step (@StepUsing_FP_IllegalRM _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_step (@StepUsing_CSR _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_step (@StepUsing_CSRFault _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_step (@StepUsing_ECall _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_step (@StepUsing_EBreak _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_step (@StepUsing_MRET _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_step (@StepUsing_SRET _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_step (@StepUsing_XRetFault _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_step (@StepUsing_WFI _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_step (@StepUsing_WFIFault _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_step (@StepUsing_Fence _ translate_addr E emit) Hfetch_subset.
  - relax_fetch. relax_step (@StepUsing_FenceI _ translate_addr E emit) Hfetch_subset.
  - relax_fetch.
    pose proof (sfence_filter_monotone va_opt asid_opt _ _ Hfetch_subset) as Hfiltered.
    relax_step (@StepUsing_SFenceVMA _ translate_addr E emit) Hfiltered.
  - relax_fetch. relax_step (@StepUsing_SFenceVMAFault _ translate_addr E emit) Hfetch_subset.
Qed.
