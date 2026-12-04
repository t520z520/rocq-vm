From Stdlib Require Import List String ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun Sv39Equiv
  Sv39EquivPteRead Sv39EquivWalkRun Sv39EquivWalkBody Sv39EquivCheckedPte
  Sv39EquivCanonical Sv39EquivTranslateFault Sv39EquivPteBusFault Sv39EquivPtwAbort
  Sv39EquivCheckedPteAbort Sv39EquivProtection Sv39EquivPtePmp Sv39EquivPtePma
  Sv39EquivProtectedPte MemComposition.

Import ListNotations Sv39Equiv Sv39EquivWalkRun.
Open Scope Z_scope.

(** Observe both successful PTE reads and accepted abort responses in
    chronological order. Termination stays in [pte_sail_failure]. *)
Definition ptw_abort_txns base size (tr : list (SI.iEvent (fun _ => ST.exception))) : list BusTxn :=
  flat_map (fun event => pte_ram_read_txns base size event ++ pte_abort_event_txns base size event) tr.

Lemma ptw_abort_txns_app base size tr next :
  ptw_abort_txns base size (tr ++ next) =
  ptw_abort_txns base size tr ++ ptw_abort_txns base size next.
Proof. unfold ptw_abort_txns. apply flat_map_app. Qed.

Lemma ptw_abort_txns_completed base size A (m : ST.M A) start v finish tr :
  sail_run (registers_and_pte_reads base size) m start v finish tr ->
  ptw_abort_txns base size tr = ptw_read_txns base size tr.
Proof.
  induction 1 as [|T oc k st value st' answer finish tr Hhandle Hrun IH]; [reflexivity |].
  change ((pte_ram_read_txns base size (SI.IEvent oc value) ++
    pte_abort_event_txns base size (SI.IEvent oc value)) ++ ptw_abort_txns base size tr =
    pte_ram_read_txns base size (SI.IEvent oc value) ++ ptw_read_txns base size tr).
  assert (Hno_abort : pte_abort_event_txns base size (SI.IEvent oc value) = []).
  { destruct oc; try reflexivity.
    destruct value as [[data tags] | []]; [reflexivity |].
    destruct st as [s ram].
    cbn [registers_and_pte_reads with_pte_ram_reads] in Hhandle.
    cbn [pte_abort_event_txns].
    lazymatch goal with
    | |- context [pte_ram_read_access base size ?req] =>
        destruct (pte_ram_read_access base size req) as [[[pa width] kind] |]
    end; [discriminate | reflexivity]. }
  now rewrite IH, Hno_abort, app_nil_r.
Qed.

Lemma ptw_abort_txns_abort_event base size pa :
  range_contains base size pa W8 = true ->
  ptw_abort_txns base size [pte_abort_event pa] = [(BusLoad pa W8 RPTW, BusFault)].
Proof.
  intro Hrange. unfold ptw_abort_txns, pte_abort_event.
  cbn [flat_map pte_ram_read_txns pte_abort_event_txns].
  now rewrite pte_read_request_access, app_nil_r.
Qed.

(** Protection passes before the selected PTE access receives the abort. *)
Theorem sail_sv39_protected_abort_read cfg cs base size abort_at va s ram level table :
  let pa := sv39_walk_pte_address va level table in
  R_pte_pma_regions cfg s ->
  sv39_pte_pmp_profile (csr_pmp cs) s pa ->
  sv39_pte_ram_placement base size s pa ->
  pmp_check (csr_pmp cs) PrivS pa W8 AccLoad = true ->
  pma_check_access cfg pa W8 AccLoad false true <> None ->
  abort_at pa = true ->
  exists tr,
    pte_sail_failure (registers_and_pte_abort base size abort_at)
      (Sail.read_pte (ST.Physaddr pa) 8) (s, ram) "exit"%string tr /\
    ptw_abort_txns base size tr = [(BusLoad pa W8 RPTW, BusFault)].
Proof.
  intros pa Hregions Hprofile [Hrange Hhtif Hclint Hsig] Hpmp_allow Hpma_allow Habort.
  destruct (sv39_pte_address_properties va level table) as [Hvalid [Halign Hnowrap]].
  destruct (sv39_pte_pmp_agrees base size (csr_pmp cs) s ram pa Hprofile Hnowrap)
    as [tpmp [Hpmp Htpmp]].
  rewrite Hpmp_allow in Hpmp.
  destruct (sail_pma_check_pte cfg base size s ram pa Hregions Hvalid Halign Hnowrap)
    as [tpma [Hpma Htpma]].
  destruct (pma_check_access cfg pa W8 AccLoad false true); [|contradiction].
  destruct (sail_pte_pma_priority_run base size pa s ram _ _ _ _ Hpma Hpmp Htpma Htpmp)
    as [tpriority [Hpriority Htpriority]].
  destruct (sail_within_mmio_readable_non_mmio_width base size s ram pa 8
    ltac:(lia) Hhtif Hclint Hsig) as [tmmio Hmmio].
  apply plain_read_run_no_pte in Hmmio as [Hmmio Htmmio].
  destruct (sail_read_pte_injected_ram_abort base size abort_at pa (s, ram) _ tpriority tpmp tmmio
    Halign Hrange Habort Hpriority Htpriority Hpmp Htpmp Hmmio Htmmio) as [Hread _].
  exists (tpriority ++ tpmp ++ tmmio ++ [pte_abort_event pa]). split; [exact Hread |].
  rewrite !ptw_abort_txns_app.
  rewrite (ptw_abort_txns_completed _ _ _ _ _ _ _ _ Hpriority),
    (ptw_abort_txns_completed _ _ _ _ _ _ _ _ Hpmp), (ptw_abort_txns_completed _ _ _ _ _ _ _ _ Hmmio).
  now rewrite Htpriority, Htpmp, Htmmio, ptw_abort_txns_abort_event.
Qed.

Lemma sail_sv39_translate_walk_abort {State} (handle : effect_handler_on State)
    va asid vmid table access priv mxr do_sum s s_lookup s_walk t_lookup t_event t_walk :
  sail_run handle (Sail.lookup_TLB 39 asid vmid (va_vpn va) ST.S_Stage)
    s None s_lookup t_lookup ->
  sail_run handle (Sail.generate_event ST.EV_TLB_MISS) s_lookup tt s_walk t_event ->
  pte_sail_failure handle (Sail.pt_walk 39 (@to_sail_word 27 (va_vpn va))
    access priv mxr do_sum table 2 false ST.S_Stage tt) s_walk "exit"%string t_walk ->
  pte_sail_failure handle (Sail.translate 39 asid vmid table (va_vpn va)
    access priv mxr do_sum ST.S_Stage tt) s "exit"%string (t_lookup ++ t_event ++ t_walk).
Proof.
  intros Hlookup Hevent Hwalk.
  unfold Sail.translate.
  eapply pte_run_then_failure; [exact Hlookup |].
  eapply pte_run_then_failure; [exact Hevent |].
  unfold Sail.translate_TLB_miss.
  now apply pte_failure_bind.
Qed.


(** The canonical translation entry point adds only register effects
    before the failing walk. The lookup is the actual S-stage TLB miss. *)
Theorem sail_sv39_translateAddr_injected_abort_from_walk cs vm_priv vm_access
    base size abort_at va s ram access priv walk_tr :
  let eff := effective_priv cs vm_priv vm_access in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv eff priv ->
  sv39_permission_access vm_access access ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
  s_stage_tlb_misses s (satp_asid (csr_satp cs)) (Sail.zeros' 14) (va_vpn va) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) s))
    (MachineWord.N_to_word 1 1) = true ->
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) =
    MachineWord.N_to_word 2 2 ->
  (priv = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  pte_sail_failure (registers_and_pte_abort base size abort_at)
    (Sail.pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
      (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
      table 2 false ST.S_Stage tt) (s, ram) "exit"%string walk_tr ->
  exists prefix,
    pte_sail_failure (registers_and_pte_abort base size abort_at)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram) "exit"%string (prefix ++ walk_tr) /\
    ptw_read_txns base size prefix = [] /\ ptw_abort_txns base size prefix = [].
Proof.
  intros eff table Hactive Hcanon Hpriv Haccess Hsatp Hstatus Hmiss
    Hmisa Hsxl Huser Hwalk.
  destruct (s_stage_tlb_misses_run base size s ram (satp_asid (csr_satp cs)) (Sail.zeros' 14)
    (va_vpn va) Hmiss) as [t_lookup [Hlookup Ht_lookup]].
  destruct (s_stage_miss_event_run base size s ram) as [t_event [Hevent Ht_event]].
  destruct (s_stage_asid_run base size s ram cs Hsatp) as [t_asid [Hasid Ht_asid]].
  destruct (s_stage_root_run base size s ram cs Hsatp) as [t_table [Htable Ht_table]].
  destruct (s_stage_mstatus_runs base size s ram cs Hstatus)
    as [t_mxr [t_sum [Hmxr [Hsum [Ht_mxr Ht_sum]]]]].
  destruct (sail_sv39_mode_from_registers base size s ram cs eff priv Hpriv Hactive Hsatp Hmisa Hsxl)
    as [t_mode [Hmode Ht_mode]].
  destruct (sail_sv39_svukte_unqualified base size s ram eff priv access Hpriv Huser)
    as [t_ukte [Hukte Ht_ukte]].
  pose (handle := registers_and_pte_abort base size abort_at).
  assert (Hextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { apply registers_and_pte_abort_reject_extra. }
  assert (Hlift : forall A (m : ST.M A) x tr,
    sail_run (registers_and_pte_reads base size) m (s, ram) x (s, ram) tr ->
    ptw_read_txns base size tr = [] -> sail_run handle m (s, ram) x (s, ram) tr).
  { intros A m x tr Hrun Htrace. now apply registers_and_pte_abort_lift_no_pte_reads. }
  pose proof (sail_sv39_translate_walk_abort handle va (satp_asid (csr_satp cs))
    (Sail.zeros' 14) table access priv (bv_bit (csr_mstatus cs) mstatus_MXR_bit)
    (bv_bit (csr_mstatus cs) mstatus_SUM_bit) (s, ram) (s, ram) (s, ram)
    t_lookup t_event walk_tr (Hlift _ _ _ _ Hlookup Ht_lookup)
    (Hlift _ _ _ _ Hevent Ht_event) Hwalk) as Htranslate.
  assert (Hvalid : @Sail.translate_validate_address 64 va 39 ST.S_Stage =
    Values.Ok (bv_extract 0 39 va)).
  { now rewrite sail_sv39_validate_address, Hcanon. }
  assert (Htranslated : pte_sail_failure handle
    (Sail.translate 39 (satp_asid (csr_satp cs)) (Sail.zeros' 14) table
      (@subrange_vec_dec 39 (bv_extract 0 39 va) 38 12) access priv
      (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
      ST.S_Stage tt) (s, ram) "exit"%string
    (t_lookup ++ t_event ++ walk_tr)).
  { rewrite (sail_sv39_validated_vpn va). exact Htranslate. }
  pose proof (s_stage_vmid_run base size s ram) as Hvmid.
  pose proof (sail_sv39_translate_stage_abort handle va (bv_extract 0 39 va) access priv (s, ram)
    (satp_asid (csr_satp cs)) (Sail.zeros' 14) (bv_bit (csr_mstatus cs) mstatus_MXR_bit)
    (bv_bit (csr_mstatus cs) mstatus_SUM_bit) table "exit"%string
    t_asid [] t_mxr t_sum t_table
    (t_lookup ++ t_event ++ walk_tr) Hvalid
    (Hlift _ _ _ _ Hasid Ht_asid) (Hlift _ _ _ _ Hvmid eq_refl)
    (Hlift _ _ _ _ Hmxr Ht_mxr) (Hlift _ _ _ _ Hsum Ht_sum) (Hlift _ _ _ _ Htable Ht_table)
    Htranslated) as Hstage.
  pose proof (sail_sv39_translateAddr_abort_from_stage handle (ST.Virtaddr va) access priv
    vm_access eff (s, ram) "exit"%string t_mode t_ukte _ Hpriv Haccess Hextra
    (Hlift _ _ _ _ Hmode Ht_mode) (Hlift _ _ _ _ Hukte Ht_ukte) Hstage) as Hendpoint.
  exists (t_mode ++ t_ukte ++ t_mode ++ t_asid ++ t_mxr ++ t_sum ++ t_table ++
    t_lookup ++ t_event).
  split.
  - repeat rewrite <- List.app_assoc. exact Hendpoint.
  - split.
    + now rewrite !ptw_read_txns_app, Ht_mode, Ht_ukte, Ht_asid, Ht_mxr, Ht_sum, Ht_table,
        Ht_lookup, Ht_event.
    + rewrite !ptw_abort_txns_app.
      rewrite (ptw_abort_txns_completed _ _ _ _ _ _ _ _ Hmode),
        (ptw_abort_txns_completed _ _ _ _ _ _ _ _ Hukte),
        (ptw_abort_txns_completed _ _ _ _ _ _ _ _ Hasid),
        (ptw_abort_txns_completed _ _ _ _ _ _ _ _ Hmxr),
        (ptw_abort_txns_completed _ _ _ _ _ _ _ _ Hsum),
        (ptw_abort_txns_completed _ _ _ _ _ _ _ _ Htable),
        (ptw_abort_txns_completed _ _ _ _ _ _ _ _ Hlookup),
        (ptw_abort_txns_completed _ _ _ _ _ _ _ _ Hevent).
      now rewrite Ht_mode, Ht_ukte, Ht_asid, Ht_mxr, Ht_sum, Ht_table, Ht_lookup, Ht_event.
Qed.
