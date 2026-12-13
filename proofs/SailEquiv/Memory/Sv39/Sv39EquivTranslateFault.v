From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun Sv39Equiv
  Sv39EquivPteRead Sv39EquivWalkRun Sv39EquivWalkBody Sv39TranslateWrapper
  Sv39EquivCanonical Sv39EquivAdFault.

Import ListNotations Sv39Equiv Sv39EquivWalkRun.
Open Scope Z_scope.

(** The wrapper may read architectural registers. These reads do not
    contribute to the projected W8 page-table transactions. *)
Local Ltac run_pte_register_reads :=
  first [apply SailRunRet | eapply SailRunNext; [reflexivity | run_pte_register_reads]].

Lemma s_stage_asid_run base size s ram cs :
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  exists tr, sail_run (registers_and_pte_reads base size) (Sail.get_asid ST.S_Stage)
      (s, ram) (satp_asid (csr_satp cs)) (s, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intro Hsatp. unfold Sail.get_asid. cbn iota.
  eexists. split.
  - eapply SailRunNext; [reflexivity |].
    rewrite Hsatp. apply SailRunRet.
  - reflexivity.
Qed.

Lemma s_stage_root_run base size s ram cs :
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  exists tr, sail_run (registers_and_pte_reads base size) (Sail.xatp_to_ppn ST.S_Stage)
      (s, ram) (Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs))) (s, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intro Hsatp. eexists. split.
  - unfold Sail.xatp_to_ppn. eapply SailRunNext; [reflexivity |].
    rewrite Hsatp. apply SailRunRet.
  - reflexivity.
Qed.

Lemma s_stage_vmid_run base size s ram :
  sail_run (registers_and_pte_reads base size) (Sail.get_vmid ST.S_Stage)
    (s, ram) (Sail.zeros' 14) (s, ram) [].
Proof. constructor. Qed.

Lemma s_stage_miss_event_run base size s ram :
  exists tr, sail_run (registers_and_pte_reads base size) (Sail.generate_event ST.EV_TLB_MISS)
    (s, ram) tt (s, ram) tr /\ ptw_read_txns base size tr = [].
Proof. unfold Sail.generate_event. eexists. split; [run_pte_register_reads | reflexivity]. Qed.

(** A lookup misses when the hash selects an empty slot or an occupied slot
    whose entry fails Sail's S-stage match. *)
Definition s_stage_tlb_misses (s : ST.regstate) (asid : mword 16)
    (vmid : mword 14) (vpn : mword 27) : Prop :=
  match vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
    (Sail.tlb_hash 39 vpn ST.S_Stage) with
  | None => True
  | Some entry => Sail.match_TLB_Entry entry asid vmid
      (@Sail.sign_extend' 27 47 vpn) ST.S_Stage = false
  end.

Lemma s_stage_tlb_misses_empty s asid vmid (vpn : mword 27) :
  vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
    (Sail.tlb_hash 39 vpn ST.S_Stage) = None ->
  s_stage_tlb_misses s asid vmid vpn.
Proof. unfold s_stage_tlb_misses. now intros ->. Qed.

Lemma s_stage_tlb_misses_run base size s ram asid vmid (vpn : mword 27) :
  s_stage_tlb_misses s asid vmid vpn ->
  exists tr, sail_run (registers_and_pte_reads base size) (Sail.lookup_TLB 39 asid vmid vpn ST.S_Stage)
    (s, ram) None (s, ram) tr /\ ptw_read_txns base size tr = [].
Proof.
  unfold s_stage_tlb_misses. intro Hmiss. unfold Sail.lookup_TLB. eexists. split.
  - eapply SailRunNext; [reflexivity |]. cbn beta zeta.
    lazymatch goal with
    | |- context [vec_access_dec ?entries ?index] =>
      change (match vec_access_dec entries index with
        | None => True
        | Some entry => Sail.match_TLB_Entry entry asid vmid
            (@Sail.sign_extend' 27 47 vpn) ST.S_Stage = false
        end) in Hmiss;
      destruct (vec_access_dec entries index)
    end.
    + lazymatch goal with
      | |- context [Sail.match_TLB_Entry ?entry ?aid ?mid ?tag ?stage] =>
        assert (Hselected_match : Sail.match_TLB_Entry entry aid mid tag stage = false)
          by exact Hmiss;
        rewrite Hselected_match
      end. constructor.
    + constructor.
  - reflexivity.
Qed.

Lemma s_stage_tlb_miss_run base size s ram asid vmid (vpn : mword 27) :
  vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
    (Sail.tlb_hash 39 vpn ST.S_Stage) = None ->
  exists tr, sail_run (registers_and_pte_reads base size) (Sail.lookup_TLB 39 asid vmid vpn ST.S_Stage)
    (s, ram) None (s, ram) tr /\ ptw_read_txns base size tr = [].
Proof.
  intro Hslot. apply s_stage_tlb_misses_run, s_stage_tlb_misses_empty, Hslot.
Qed.

Local Lemma s_stage_flag_test (w : word64) (i : N) :
  @eq_vec 1 (bv_extract i 1 w) (MachineWord.N_to_word 1 1) = bv_bit w i.
Proof.
  assert (Hv : bv_unsigned (bv_extract i 1 w) = Z.b2z (bv_bit w i)).
  { rewrite bv_extract_unsigned, Z.shiftr_div_pow2 by lia.
    unfold bv_wrap, bv_modulus, bv_bit.
    rewrite Z.testbit_spec' by lia. reflexivity. }
  destruct (bv_bit w i); cbn in Hv |- *.
  - apply eq_vec_true_iff, bv_eq. exact Hv.
  - apply eq_vec_false_iff. intro H. apply (f_equal bv_unsigned) in H.
    change (bv_unsigned (bv_extract i 1 w) = 1) in H.
    rewrite Hv in H. discriminate.
Qed.

Lemma s_stage_mstatus_runs base size s ram cs :
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
  exists t_mxr t_sum,
    sail_run (registers_and_pte_reads base size) (Sail.get_mxr ST.S_Stage)
      (s, ram) (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (s, ram) t_mxr /\
    sail_run (registers_and_pte_reads base size) (Sail.get_sum ST.S_Stage)
      (s, ram) (bv_bit (csr_mstatus cs) mstatus_SUM_bit) (s, ram) t_sum /\
    ptw_read_txns base size t_mxr = [] /\ ptw_read_txns base size t_sum = [].
Proof.
  intro Hstatus. eexists. eexists. split.
  - unfold Sail.get_mxr. eapply SailRunNext; [reflexivity |].
    rewrite Hstatus.
    replace (@eq_vec 1 (Sail._get_Mstatus_MXR (csr_mstatus cs)) ('b"1"))
      with (bv_bit (csr_mstatus cs) mstatus_MXR_bit) by (symmetry; apply s_stage_flag_test).
    constructor.
  - split.
    + unfold Sail.get_sum. eapply SailRunNext; [reflexivity |].
      rewrite Hstatus.
      replace (@eq_vec 1 (Sail._get_Mstatus_SUM (csr_mstatus cs)) ('b"1"))
        with (bv_bit (csr_mstatus cs) mstatus_SUM_bit) by (symmetry; apply s_stage_flag_test).
      constructor.
    + split; reflexivity.
Qed.
Lemma s_stage_translate_from_miss base size asid vmid table vpn access priv
    mxr sum s ram s' ram' result t_lookup t_event t_miss :
  sail_run (registers_and_pte_reads base size) (Sail.lookup_TLB 39 asid vmid vpn ST.S_Stage)
    (s, ram) None (s, ram) t_lookup ->
  sail_run (registers_and_pte_reads base size) (Sail.generate_event ST.EV_TLB_MISS)
    (s, ram) tt (s, ram) t_event ->
  sail_run (registers_and_pte_reads base size)
    (Sail.translate_TLB_miss 39 asid vmid table vpn access priv mxr sum ST.S_Stage tt)
    (s, ram) result (s', ram') t_miss ->
  sail_run (registers_and_pte_reads base size)
    (Sail.translate 39 asid vmid table vpn access priv mxr sum ST.S_Stage tt)
    (s, ram) result (s', ram') (t_lookup ++ t_event ++ t_miss).
Proof.
  intros Hlookup Hevent Hmiss. unfold Sail.translate.
  eapply sail_run_bind; [exact Hlookup |].
  eapply sail_run_bind; [exact Hevent | exact Hmiss].
Qed.

(** The fault suffix shared by recursive walk faults and Svade A/D faults.
    The miss computation supplies the projected PTE reads. The other
    S-stage operations contribute only register reads. *)
Theorem sv39_translate_fault_from_lookup_miss cfg cs tlb vm_priv vm_access
    base size va s ram access priv validated (table : mword 44) txns fault context
    t_mode t_ukte t_miss :
  translation_active cs (effective_priv cs vm_priv vm_access) = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv (effective_priv cs vm_priv vm_access) priv ->
  sv39_permission_access vm_access access ->
  @Sail.translate_validate_address 64 va 39 ST.S_Stage = Values.Ok validated ->
  @subrange_vec_dec 39 validated 38 12 = va_vpn va ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
  table = Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) ->
  s_stage_tlb_misses s (satp_asid (csr_satp cs)) (Sail.zeros' 14) (va_vpn va) ->
  sail_run (registers_and_pte_reads base size) (Sail.satp_mode priv)
    (s, ram) ST.Sv39 (s, ram) t_mode ->
  ptw_read_txns base size t_mode = [] ->
  sail_run (registers_and_pte_reads base size) (Sail.is_svukte_qualified access priv ST.Sv39)
    (s, ram) false (s, ram) t_ukte ->
  ptw_read_txns base size t_ukte = [] ->
  sv39_ptw cfg cs (effective_priv cs vm_priv vm_access) vm_access va 2 (bv_unsigned table)
    txns None (Some (sv39_walk_exception vm_access fault)) ->
  sail_run (registers_and_pte_reads base size)
    (Sail.translate_TLB_miss 39 (satp_asid (csr_satp cs)) (Sail.zeros' 14) table (va_vpn va)
      access priv (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
      ST.S_Stage tt)
    (s, ram) (Values.Err (fault, tt)) (s, ram) t_miss ->
  ptw_read_txns base size t_miss = txns ->
  Sail.build_exception_context (ST.Virtaddr va) (Sail.zeros' 64) access fault ST.S_Stage =
    ST.returnM context ->
  translate_addr cfg cs tlb vm_priv vm_access va txns
    (TransFault (sv39_walk_exception vm_access fault)) /\
  exists tr, sail_run (registers_and_pte_reads base size)
    (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram)
    (Values.Err (context, tt)) (s, ram) tr /\ ptw_read_txns base size tr = txns.
Proof.
  intros Hactive Hcanonical Hpriv Haccess Hvalid Hvpn Hsatp Hstatus -> Hslot
    Hmode Hmode_trace Hukte Hukte_trace Hvm Hmiss Htrace Hcontext.
  split.
  { apply Trans_PtwFault; [exact Hactive | exact Hcanonical |].
    pose proof (sail_satp_ppn_eq (csr_satp cs)) as Hppn.
    unfold to_sail_word in Hppn. now rewrite Hppn in Hvm. }
  destruct (s_stage_asid_run base size s ram cs Hsatp) as [t_asid [Hasid Hasid_trace]].
  destruct (s_stage_root_run base size s ram cs Hsatp) as [t_root [Hroot Hroot_trace]].
  destruct (s_stage_mstatus_runs base size s ram cs Hstatus)
    as [t_mxr [t_sum [Hmxr [Hsum [Hmxr_trace Hsum_trace]]]]].
  destruct (s_stage_tlb_misses_run base size s ram (satp_asid (csr_satp cs))
    (Sail.zeros' 14) (va_vpn va) Hslot) as [t_lookup [Hlookup Hlookup_trace]].
  destruct (s_stage_miss_event_run base size s ram) as [t_event [Hevent Hevent_trace]].
  pose proof (s_stage_translate_from_miss _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hlookup Hevent Hmiss) as Htranslate.
  assert (Hstage : sail_run (registers_and_pte_reads base size)
      (@Sail.translate_stage 64 39 va access priv ST.S_Stage) (s, ram)
      (Values.Err (fault, tt)) (s, ram)
      (t_asid ++ [] ++ t_mxr ++ t_sum ++ t_root ++ t_lookup ++ t_event ++ t_miss)).
  { eapply sail_translate_stage_sv39_fault_from_translate;
      [exact Hvalid | exact Hasid | apply s_stage_vmid_run | exact Hmxr | exact Hsum | exact Hroot |].
    now rewrite Hvpn. }
  eexists. split.
  - eapply sail_translateAddr_s_stage_from_vs_stage; try eassumption.
    + eapply sail_translate_vs_stage_sv39_from_stage; [exact Hpriv | exact Hmode | exact Hstage].
    + exists context. split; [reflexivity |]. rewrite Hcontext. constructor.
  - rewrite !ptw_read_txns_app. cbn [ptw_read_txns flat_map].
    now rewrite Hmode_trace, Hukte_trace, Hasid_trace, Hmxr_trace, Hsum_trace,
      Hroot_trace, Hlookup_trace, Hevent_trace, Htrace, app_nil_r.
Qed.

Theorem sv39_translate_fault_from_miss cfg cs tlb vm_priv vm_access
    base size va s ram access priv validated (table : mword 44) txns fault context
    t_mode t_ukte t_miss :
  translation_active cs (effective_priv cs vm_priv vm_access) = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv (effective_priv cs vm_priv vm_access) priv ->
  sv39_permission_access vm_access access ->
  @Sail.translate_validate_address 64 va 39 ST.S_Stage = Values.Ok validated ->
  @subrange_vec_dec 39 validated 38 12 = va_vpn va ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
  table = Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) ->
  vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
    (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage) = None ->
  sail_run (registers_and_pte_reads base size) (Sail.satp_mode priv)
    (s, ram) ST.Sv39 (s, ram) t_mode ->
  ptw_read_txns base size t_mode = [] ->
  sail_run (registers_and_pte_reads base size) (Sail.is_svukte_qualified access priv ST.Sv39)
    (s, ram) false (s, ram) t_ukte ->
  ptw_read_txns base size t_ukte = [] ->
  sv39_ptw cfg cs (effective_priv cs vm_priv vm_access) vm_access va 2 (bv_unsigned table)
    txns None (Some (sv39_walk_exception vm_access fault)) ->
  sail_run (registers_and_pte_reads base size)
    (Sail.translate_TLB_miss 39 (satp_asid (csr_satp cs)) (Sail.zeros' 14) table (va_vpn va)
      access priv (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
      ST.S_Stage tt)
    (s, ram) (Values.Err (fault, tt)) (s, ram) t_miss ->
  ptw_read_txns base size t_miss = txns ->
  Sail.build_exception_context (ST.Virtaddr va) (Sail.zeros' 64) access fault ST.S_Stage =
    ST.returnM context ->
  translate_addr cfg cs tlb vm_priv vm_access va txns
    (TransFault (sv39_walk_exception vm_access fault)) /\
  exists tr, sail_run (registers_and_pte_reads base size)
    (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram)
    (Values.Err (context, tt)) (s, ram) tr /\ ptw_read_txns base size tr = txns.
Proof.
  intros. eapply sv39_translate_fault_from_lookup_miss; eauto using s_stage_tlb_misses_empty.
Qed.

(** The recursive walk evidence needed to cover the architectural faults
    on the S-stage Sv39 TLB-miss path. *)
Inductive sv39_translate_fault_reads cfg cs vm_priv vm_access base size va s ram
    access priv table : list BusTxn -> ST.PTW_Error -> Prop :=
| Sv39TranslateWalkFault txns fault :
    sv39_fault_walk_reads cfg cs base size va s ram 2 table txns fault ->
    sv39_translate_fault_reads cfg cs vm_priv vm_access base size va s ram access priv table txns fault
| Sv39TranslatePermissionFault txns :
    sv39_permission_fault_reads cfg cs vm_priv vm_access base size va s ram 2 table txns ->
    sv39_translate_fault_reads cfg cs vm_priv vm_access base size va s ram access priv table
      txns (ST.PTW_No_Permission tt)
| Sv39TranslateAdFault txns leaf :
    sv39_ad_fault_walk_reads cfg cs vm_access access priv base size va s ram 2 table txns leaf ->
    sv39_translate_fault_reads cfg cs vm_priv vm_access base size va s ram access priv table
      txns (ST.PTW_PTE_Needs_Update tt).

Local Lemma s_stage_walk_fault_kind cfg cs base size va s ram level table txns fault :
  sv39_fault_walk_reads cfg cs base size va s ram level table txns fault ->
  fault = ST.PTW_Invalid_PTE tt \/ fault = ST.PTW_Misaligned tt \/
  fault = ST.PTW_No_Permission tt \/ fault = ST.PTW_No_Access tt.
Proof. induction 1; auto. Qed.

Theorem sv39_translate_canonical_fault_agrees_on_miss_with_context cfg cs tlb vm_priv vm_access
    base size va s ram access priv txns fault :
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
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  sv39_translate_fault_reads cfg cs eff vm_access base size va s ram access priv table txns fault ->
  translate_addr cfg cs tlb vm_priv vm_access va txns
    (TransFault (sv39_walk_exception vm_access fault)) /\
  exists tr context,
    sail_run (registers_and_pte_reads base size)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram)
      (Values.Err (context, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = txns /\
    Sail.build_exception_context (ST.Virtaddr va) (Sail.zeros' 64) access fault ST.S_Stage =
      ST.returnM context /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code (sv39_walk_exception vm_access fault)) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false.
Proof.
  intros eff table Hactive Hcanonical Hpriv Haccess Hsatp Hstatus Hslot
    Hmisa Hsxl Huser Hsse Hpbmt Hreads.
  destruct (sail_sv39_mode_from_registers base size s ram cs eff priv Hpriv Hactive
    Hsatp Hmisa Hsxl) as [t_mode [Hmode Hmode_trace]].
  destruct (sail_sv39_svukte_unqualified base size s ram eff priv access Hpriv Huser)
    as [t_ukte [Hukte Hukte_trace]].
  assert (Hvalid : @Sail.translate_validate_address 64 va 39 ST.S_Stage =
      Values.Ok (bv_extract 0 39 va)).
  { now rewrite sail_sv39_validate_address, Hcanonical. }
  assert (Hmiss : sv39_ptw cfg cs eff vm_access va 2 (bv_unsigned table)
      txns None (Some (sv39_walk_exception vm_access fault)) /\
      exists tr, sail_run (registers_and_pte_reads base size)
        (Sail.translate_TLB_miss 39 (satp_asid (csr_satp cs)) (Sail.zeros' 14) table (va_vpn va)
          access priv (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
          ST.S_Stage tt)
        (s, ram) (Values.Err (fault, tt)) (s, ram) tr /\ ptw_read_txns base size tr = txns).
  { destruct Hreads as [txns fault Hwalk | txns Hperm | txns leaf Had].
    - destruct (sv39_fault_walk_entry_agrees cfg cs eff vm_access base size va s ram
        2%nat table txns fault access priv
        (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
        ltac:(lia) Hsse Hpbmt Hwalk)
        as [Hvm [tr [Hrun Htrace]]].
      split; [exact Hvm |]. exists tr. split; [|exact Htrace].
      now apply sail_translate_tlb_miss_sv39_fault.
    - destruct (sv39_permission_fault_walk_entry_agrees cfg cs eff vm_access base size va s ram
        2%nat table txns access priv ltac:(lia) Hpriv Haccess Hsse Hpbmt Hperm)
        as [Hvm [tr [Hrun Htrace]]].
      split; [exact Hvm |]. exists tr. split; [|exact Htrace].
      now apply sail_translate_tlb_miss_sv39_fault.
    - destruct (sv39_ad_fault_tlb_miss_agrees cfg cs eff vm_access base size va s ram
        table txns leaf access priv (satp_asid (csr_satp cs)) (Sail.zeros' 14)
        Hpriv Haccess Hsse Hpbmt Had) as [Hvm [tr [out [_ [_ [Hrun Htrace]]]]]].
      split; [exact Hvm |]. exists tr. now split. }
  assert (Hcontext : exists context,
    Sail.build_exception_context (ST.Virtaddr va) (Sail.zeros' 64) access fault ST.S_Stage =
      ST.returnM context /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code (sv39_walk_exception vm_access fault)) /\
    ST.ExceptionContext_excinfo context = va /\ ST.ExceptionContext_excinfo_is_gva context = false).
  { destruct Hreads as [txns fault Hwalk | txns Hperm | txns leaf Had].
    - apply sail_sv39_fault_exception_context; [exact Haccess |].
      eapply s_stage_walk_fault_kind. exact Hwalk.
    - apply sail_sv39_fault_exception_context; [exact Haccess | auto].
    - now apply sail_sv39_ad_fault_exception_context. }
  destruct Hmiss as [Hvm [t_miss [Hmiss Htrace]]].
  destruct Hcontext as [context [Hbuild [Hcode [Hva Hgva]]]].
  destruct (sv39_translate_fault_from_lookup_miss cfg cs tlb vm_priv vm_access base size va s ram
    access priv (bv_extract 0 39 va) table txns fault context t_mode t_ukte t_miss
    Hactive Hcanonical Hpriv Haccess Hvalid (sail_sv39_validated_vpn va) Hsatp Hstatus
    eq_refl Hslot Hmode Hmode_trace Hukte Hukte_trace Hvm Hmiss Htrace Hbuild)
    as [Htranslated [tr [Hrun Hproject]]].
  split; [exact Htranslated |]. exists tr, context. repeat split; assumption.
Qed.

Theorem sv39_translate_canonical_fault_agrees_on_miss cfg cs tlb vm_priv vm_access
    base size va s ram access priv txns fault :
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
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  sv39_translate_fault_reads cfg cs eff vm_access base size va s ram access priv table txns fault ->
  translate_addr cfg cs tlb vm_priv vm_access va txns
    (TransFault (sv39_walk_exception vm_access fault)) /\
  exists tr context,
    sail_run (registers_and_pte_reads base size)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram)
      (Values.Err (context, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = txns /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code (sv39_walk_exception vm_access fault)) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false.
Proof.
  intros eff table Hactive Hcanon Hpriv Haccess Hsatp Hstatus Hmiss Hmisa Hsxl Huser Hsse Hpbmt Hreads.
  destruct (sv39_translate_canonical_fault_agrees_on_miss_with_context cfg cs tlb vm_priv vm_access
    base size va s ram access priv txns fault Hactive Hcanon Hpriv Haccess Hsatp Hstatus Hmiss
    Hmisa Hsxl Huser Hsse Hpbmt Hreads) as (Hsource & tr & context & Hrun & Htrace & _ & Hcode & Hva & Hgva).
  split; [exact Hsource |]. exists tr, context. repeat split; assumption.
Qed.

Theorem sv39_translate_canonical_fault_agrees cfg cs tlb vm_priv vm_access
    base size va s ram access priv txns fault :
  let eff := effective_priv cs vm_priv vm_access in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv eff priv ->
  sv39_permission_access vm_access access ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
  vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
    (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage) = None ->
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
  sv39_translate_fault_reads cfg cs eff vm_access base size va s ram access priv table txns fault ->
  translate_addr cfg cs tlb vm_priv vm_access va txns
    (TransFault (sv39_walk_exception vm_access fault)) /\
  exists tr context,
    sail_run (registers_and_pte_reads base size)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, ram)
      (Values.Err (context, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = txns /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code (sv39_walk_exception vm_access fault)) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false.
Proof.
  intros. eapply sv39_translate_canonical_fault_agrees_on_miss; eauto using s_stage_tlb_misses_empty.
Qed.
