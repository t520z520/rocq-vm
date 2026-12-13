From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Sv39 CSR.
From RocqVMProofs.SailEquiv Require CsrEquiv_SupervisorRw TrapEquivProjection
  SailBareTranslate.
From RocqVMProofs.SailEquiv Require Import SailRun Sv39EquivPteRead
  Sv39EquivWalkRun Sv39EquivWalkBody Sv39TranslateWrapper.
From RocqVMProofs.SailEquiv Require RamReadAdapter Sv39Equiv.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

Local Lemma sv39_high_bits (va : vaddr) i :
  0 <= i < 25 ->
  Z.testbit (bv_unsigned (bv_extract 39 25 va)) i =
  Z.testbit (bv_unsigned va) (i + 39).
Proof.
  intro Hi. rewrite bv_extract_unsigned.
  rewrite bv_wrap_spec_low by (change (0 <= i < 25); exact Hi).
  rewrite Z.shiftr_spec by lia. reflexivity.
Qed.

Local Lemma s_stage_lift_register_run base size (ram : RamState) A
    (m : ST.M A) s x s' tr :
  sail_run (with_registers reject_effects) m s x s' tr ->
  sail_run (registers_and_pte_reads base size) m (s, ram) x (s', ram) tr /\
  ptw_read_txns base size tr = [].
Proof.
  intro Hrun. split.
  - apply (sail_run_embed (with_registers reject_effects)
      (registers_and_pte_reads base size) (fun s => (s, ram))); [|exact Hrun].
    intros U oc st ans st' H. destruct oc; try discriminate H;
      cbn [with_registers registers_and_pte_reads with_pte_ram_reads
        RamReadAdapter.registers_and_ram_reads with_registers_and_bus] in *;
      injection H as <- <-; reflexivity.
  - induction Hrun as [|T oc k st value sm result finish trace Hhandle Hrun IH].
    + reflexivity.
    + destruct oc; try discriminate Hhandle; exact IH.
Qed.

(** Mode selection uses MISA.S and the supervisor XLEN, then reads SATP. *)
Theorem sail_sv39_mode_from_registers base size s ram cs vm_priv priv :
  sv39_permission_priv vm_priv priv ->
  translation_active cs vm_priv = true ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) s))
    (MachineWord.N_to_word 1 1) = true ->
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) =
    MachineWord.N_to_word 2 2 ->
  exists tr, sail_run (registers_and_pte_reads base size) (Sail.satp_mode priv)
    (s, ram) ST.Sv39 (s, ram) tr /\ ptw_read_txns base size tr = [].
Proof.
  intros Hpriv Hactive Hsatp Hmisa Hsxl.
  unfold translation_active in Hactive. apply Bool.andb_true_iff in Hactive as [_ Hmode].
  apply bool_decide_eq_true in Hmode.
  assert (Hmode_bits : Sail._get_Satp64_Mode (Sail.Mk_Satp64 (csr_satp cs)) =
    MachineWord.N_to_word 4 8).
  { apply bv_eq.
    pose proof (Sv39Equiv.Sv39Equiv.sail_satp_mode_eq (csr_satp cs)) as Hbits.
    unfold Sv39Equiv.Sv39Equiv.to_sail_word in Hbits. now rewrite Hbits, Hmode. }
  destruct (CsrEquiv_SupervisorRw.Ext_S_true_runs_sup reject_effects s
    (ST.register_lookup (ST.R_bitvector_64 ST.misa) s) eq_refl Hmisa) as [t_s Hs].
  assert (Hnonmachine : Instances.generic_eq priv ST.Machine = false) by (destruct Hpriv; reflexivity).
  assert (Hor : forall m : ST.M bool,
    ST.Defs.or_boolM (ST.returnM false) m = m) by reflexivity.
  assert (Hrun : exists tr, sail_run (with_registers reject_effects)
    (Sail.satp_mode priv) s ST.Sv39 s tr).
  { unfold Sail.satp_mode. rewrite Hnonmachine, Hor. eexists.
    eapply sail_run_bind.
    - eapply sail_run_bind; [exact Hs | constructor].
    - cbn beta iota. unfold Sail.architecture.
      eapply SailRunNext; [reflexivity |]. cbn beta.
      rewrite Hsxl. cbn beta iota.
      eapply SailRunNext; [reflexivity |]. cbn beta.
      rewrite Hsatp, Hmode_bits. constructor. }
  destruct Hrun as [tr Hrun]. exists tr. now apply s_stage_lift_register_run.
Qed.

Local Lemma senvcfg_sse_write_preserves_ukte (w : mword 64) (x : mword 1) :
  Sail._get_SEnvcfg_UKTE (Sail._update_SEnvcfg_SSE w x) = Sail._get_SEnvcfg_UKTE w.
Proof.
  unfold Sail._get_SEnvcfg_UKTE, Sail._update_SEnvcfg_SSE,
    subrange_vec_dec, update_subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx, MachineWord.slice.
  rewrite !MachineWord.cast_idx_refl.
  exact (@TrapEquivProjection.extract_update_slice_other 64 w 8 1 3 1 x
    ltac:(lia) ltac:(lia) ltac:(right; lia)).
Qed.

Local Lemma senvcfg_ukte_register_run s :
  exists v tr,
    sail_run (with_registers reject_effects) (Sail.read_senvcfg tt) s v s tr /\
    Sail._get_SEnvcfg_UKTE v =
      Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s).
Proof.
  unfold Sail.read_senvcfg, Sail.inVirtualPrivilege.
  destruct (Sail.privLevel_is_virtual
    (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s)) eqn:Hvirtual.
  all: do 2 eexists; split;
    [do 4 (eapply SailRunNext; [reflexivity |]); rewrite Hvirtual;
     cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM]
    |apply senvcfg_sse_write_preserves_ukte].
  - eapply SailRunNext; [reflexivity | constructor].
  - constructor.
Qed.

(** The ordinary supervisor path cannot qualify. User accesses additionally
    require the stored Senvcfg.UKTE field to be clear. *)
Theorem sail_sv39_svukte_unqualified base size s ram vm_priv priv access :
  sv39_permission_priv vm_priv priv ->
  (priv = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  exists tr, sail_run (registers_and_pte_reads base size)
    (Sail.is_svukte_qualified access priv ST.Sv39)
    (s, ram) false (s, ram) tr /\ ptw_read_txns base size tr = [].
Proof.
  intros Hpriv Hukte.
  assert (Hnv : Instances.generic_eq priv ST.VirtualUser = false)
    by (destruct Hpriv; reflexivity).
  assert (Hand : forall m : ST.M bool,
    ST.Defs.and_boolM (ST.returnM false) m = ST.returnM false) by reflexivity.
  destruct (senvcfg_ukte_register_run s) as [v [t_cfg [Hcfg Hbit]]].
  assert (Hrun : exists tr, sail_run (with_registers reject_effects)
    (Sail.is_svukte_qualified access priv ST.Sv39) s false s tr).
  { unfold Sail.is_svukte_qualified. rewrite Hnv, Hand, SailBareTranslate.bind_return.
    cbn beta iota. eexists. eapply sail_run_bind.
    - eapply sail_run_bind; [exact Hcfg | constructor].
    - cbn beta iota. destruct Hpriv.
      + rewrite Hbit, (Hukte eq_refl).
        change (@eq_vec 1 (MachineWord.N_to_word 1 0) (MachineWord.N_to_word 1 1)) with false.
        rewrite Bool.andb_false_r. constructor.
      + constructor. }
  destruct Hrun as [tr Hrun]. exists tr. now apply s_stage_lift_register_run.
Qed.

Local Lemma sv39_sign_extended_bit (va : vaddr) i :
  0 <= i < 64 ->
  Z.testbit (bv_unsigned (bv_sign_extend 64 (bv_extract 0 39 va))) i =
  if i <? 39 then Z.testbit (bv_unsigned va) i else bv_bit va 38.
Proof.
  intro Hi.
  rewrite bv_sign_extend_unsigned, bv_wrap_spec_low by (change (0 <= i < 64); exact Hi).
  rewrite bv_extract_signed, Z.shiftr_0_r, bv_swrap_spec by lia.
  change (Z.testbit (bv_unsigned va) 38) with (bv_bit va 38).
  change (Z.of_N 39 - 1) with 38.
  destruct (Z_lt_ge_dec i 38) as [Hlow | Hsign].
  - rewrite bool_decide_eq_true_2 by exact Hlow.
    assert ((i <? 39) = true) as -> by (apply Z.ltb_lt; lia).
    reflexivity.
  - rewrite bool_decide_eq_false_2 by lia.
    destruct (Z_lt_ge_dec i 39) as [Hlow | Hhigh].
    + assert (i = 38) by lia. subst i. reflexivity.
    + assert ((i <? 39) = false) as -> by (apply Z.ltb_ge; lia).
      reflexivity.
Qed.

Local Lemma sv39_canonical_sign_extend (va : vaddr) :
  sv39_va_canonical va = true <-> va = bv_sign_extend 64 (bv_extract 0 39 va).
Proof.
  unfold sv39_va_canonical.
  replace (if bv_bit va 38 then bool_decide (bv_unsigned (bv_extract 39 25 va) = 33554431)
             else bool_decide (bv_unsigned (bv_extract 39 25 va) = 0))
    with (bool_decide (bv_unsigned (bv_extract 39 25 va) =
                          if bv_bit va 38 then Z.ones 25 else 0))
    by (destruct (bv_bit va 38); reflexivity).
  rewrite bool_decide_eq_true.
  assert (Hmask : forall i, 0 <= i < 25 ->
    Z.testbit (if bv_bit va 38 then Z.ones 25 else 0) i = bv_bit va 38).
  { intros i Hi. destruct (bv_bit va 38).
    - now apply Z.ones_spec_low.
    - apply Z.testbit_0_l. }
  split.
  - intros Htop. apply bv_eq, Z.bits_inj_iff'. intros i Hi.
    destruct (Z_lt_ge_dec i 64) as [Hbelow | Habove].
    2: rewrite !bv_unsigned_spec_high by (change (64 <= i); lia); reflexivity.
    rewrite sv39_sign_extended_bit by lia.
    destruct (i <? 39) eqn:Hlow; [reflexivity|].
    apply Z.ltb_ge in Hlow.
    replace i with ((i - 39) + 39) at 1 by lia.
    rewrite <- sv39_high_bits, Htop, Hmask by lia. reflexivity.
  - intro Heq. apply Z.bits_inj_iff'. intros i Hi.
    destruct (Z_lt_ge_dec i 25) as [Hbelow | Habove].
    + rewrite sv39_high_bits, Hmask by lia.
      transitivity (Z.testbit (bv_unsigned (bv_sign_extend 64 (bv_extract 0 39 va))) (i + 39)).
      * exact (f_equal (fun v => Z.testbit (bv_unsigned v) (i + 39)) Heq).
      * rewrite (sv39_sign_extended_bit va (i + 39)) by lia.
        rewrite (proj2 (Z.ltb_ge (i + 39) 39) ltac:(lia)). reflexivity.
    + rewrite bv_unsigned_spec_high by (change (25 <= i); lia).
      destruct (bv_bit va 38); [symmetry; apply Z.ones_spec_high; lia |].
      symmetry. apply Z.testbit_0_l.
Qed.

(** Sail validates an S-stage Sv39 address by sign-extending its low 39 bits. *)
Theorem sail_sv39_validate_address (va : vaddr) :
  @Sail.translate_validate_address 64 va 39 ST.S_Stage =
    if sv39_va_canonical va then Values.Ok (bv_extract 0 39 va)
    else Values.Err (ST.PTW_Invalid_Addr tt).
Proof.
  change ((if @eq_vec 64 va (bv_sign_extend 64 (bv_extract 0 39 va))
           then Values.Ok (bv_extract 0 39 va) else Values.Err (ST.PTW_Invalid_Addr tt)) =
          (if sv39_va_canonical va then Values.Ok (bv_extract 0 39 va)
           else Values.Err (ST.PTW_Invalid_Addr tt))).
  destruct (sv39_va_canonical va) eqn:Hcanonical.
  - apply sv39_canonical_sign_extend in Hcanonical.
    apply <- (@eq_vec_true_iff 64) in Hcanonical.
    now rewrite Hcanonical.
  - assert (Hneq : va <> bv_sign_extend 64 (bv_extract 0 39 va)).
    { intro Heq. apply sv39_canonical_sign_extend in Heq. congruence. }
    apply <- (@eq_vec_false_iff 64) in Hneq. now rewrite Hneq.
Qed.

Theorem sail_sv39_validated_vpn (va : vaddr) :
  @subrange_vec_dec 39 (bv_extract 0 39 va) 38 12 = va_vpn va.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx, MachineWord.slice. rewrite MachineWord.cast_idx_refl.
  unfold va_vpn. apply bv_eq.
  rewrite !bv_extract_unsigned, Z.shiftr_0_r.
  apply Z.bits_inj_iff'. intros i Hi.
  destruct (Z_lt_ge_dec i 27) as [Hinside | Houtside].
  - rewrite !bv_wrap_spec_low by (change (0 <= i < 27); lia).
    rewrite !Z.shiftr_spec by lia.
    rewrite bv_wrap_spec_low by (change (0 <= i + 12 < 39); lia).
    reflexivity.
  - rewrite !bv_wrap_spec_high by (change (27 <= i); lia). reflexivity.
Qed.

Theorem sail_sv39_validated_page_offset (va : vaddr) :
  @subrange_vec_dec 39 (bv_extract 0 39 va) 11 0 = bv_extract 0 12 va.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx, MachineWord.slice. rewrite MachineWord.cast_idx_refl.
  apply bv_extract_extract_gen. lia.
Qed.

(** A noncanonical address is rejected before the first stage-specific effect. *)
Theorem sail_translate_stage_sv39_noncanonical base size (va : vaddr) access priv s ram :
  sv39_va_canonical va = false ->
  sail_run (registers_and_pte_reads base size)
    (@Sail.translate_stage 64 39 va access priv ST.S_Stage)
    (s, ram) (Values.Err (ST.PTW_Invalid_Addr tt, tt)) (s, ram) [].
Proof.
  intro Hcanonical. unfold Sail.translate_stage.
  rewrite sail_sv39_validate_address, Hcanonical. constructor.
Qed.

(** Noncanonical fetch, load and store addresses give the same page fault.
    Sail reads the mode and checks Svukte before the address check. *)
Theorem sv39_translate_noncanonical_agrees cfg cs tlb vm_priv vm_access
    base size (va : vaddr) access priv s ram t_mode t_ukte :
  sv39_va_canonical va = false ->
  translation_active cs (effective_priv cs vm_priv vm_access) = true ->
  sv39_permission_priv (effective_priv cs vm_priv vm_access) priv ->
  sv39_permission_access vm_access access ->
  sail_run (registers_and_pte_reads base size) (Sail.satp_mode priv)
    (s, ram) ST.Sv39 (s, ram) t_mode ->
  sail_run (registers_and_pte_reads base size)
    (Sail.is_svukte_qualified access priv ST.Sv39) (s, ram) false (s, ram) t_ukte ->
  translate_addr cfg cs tlb vm_priv vm_access va [] (TransFault (page_fault_exc vm_access)) /\
  exists context,
    sail_run (registers_and_pte_reads base size)
      (Sail.translateAddr (ST.Virtaddr va) access priv)
      (s, ram) (Values.Err (context, tt)) (s, ram) (t_mode ++ t_ukte ++ t_mode) /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code (page_fault_exc vm_access)) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false /\
    Sail.build_exception_context (ST.Virtaddr va) (Sail.zeros' 64) access
      (ST.PTW_Invalid_Addr tt) ST.S_Stage = ST.returnM context.
Proof.
  intros Hcanonical Hactive Hpriv Haccess Hmode Hukte.
  split; [now apply Trans_NonCanonical |].
  assert (Hcontext : exists context,
    Sail.build_exception_context (ST.Virtaddr va) (Sail.zeros' 64) access
      (ST.PTW_Invalid_Addr tt) ST.S_Stage = ST.returnM context /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code (page_fault_exc vm_access)) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false).
  { destruct Haccess; eexists; repeat split; try reflexivity;
      change (bv_zero_extend 64 va = va); apply bv_zero_extend_idemp. }
  destruct Hcontext as (context & Hbuild & Hcause & Hva & Hgva).
  exists context. split; [|exact (conj Hcause (conj Hva (conj Hgva Hbuild)))].
  replace (t_mode ++ t_ukte ++ t_mode)
    with (t_mode ++ t_ukte ++ (t_mode ++ []) ++ []) by now rewrite !app_nil_r.
  eapply sail_translateAddr_s_stage_from_vs_stage;
    [exact Hpriv | exact Haccess | exact Hmode | exact Hukte | |].
  - eapply sail_translate_vs_stage_sv39_from_stage; [exact Hpriv | exact Hmode |].
    change (Sail.bits_of_virtaddr (ST.Virtaddr va)) with va.
    now apply sail_translate_stage_sv39_noncanonical.
  - exists context. split; [reflexivity |]. rewrite Hbuild. constructor.
Qed.

Corollary sv39_translate_noncanonical_from_registers cfg cs tlb vm_priv vm_access
    base size (va : vaddr) access priv s ram :
  sv39_va_canonical va = false ->
  translation_active cs (effective_priv cs vm_priv vm_access) = true ->
  sv39_permission_priv (effective_priv cs vm_priv vm_access) priv ->
  sv39_permission_access vm_access access ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) s))
    (MachineWord.N_to_word 1 1) = true ->
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) =
    MachineWord.N_to_word 2 2 ->
  (priv = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  translate_addr cfg cs tlb vm_priv vm_access va [] (TransFault (page_fault_exc vm_access)) /\
  exists tr context,
    sail_run (registers_and_pte_reads base size) (Sail.translateAddr (ST.Virtaddr va) access priv)
      (s, ram) (Values.Err (context, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = [] /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code (page_fault_exc vm_access)) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false.
Proof.
  intros Hcanonical Hactive Hpriv Haccess Hsatp Hmisa Hsxl Huser.
  destruct (sail_sv39_mode_from_registers base size s ram cs _ _
    Hpriv Hactive Hsatp Hmisa Hsxl) as [t_mode [Hmode Hmode_reads]].
  destruct (sail_sv39_svukte_unqualified base size s ram _ _ access Hpriv Huser)
    as [t_ukte [Hukte Hukte_reads]].
  destruct (sv39_translate_noncanonical_agrees cfg cs tlb vm_priv vm_access
    base size va access priv s ram t_mode t_ukte Hcanonical Hactive Hpriv Haccess Hmode Hukte)
    as (Hvm & context & Hsail & Hcause & Hva & Hgva & _).
  split; [exact Hvm |].
  exists (t_mode ++ t_ukte ++ t_mode), context. split; [exact Hsail |].
  split; [|exact (conj Hcause (conj Hva Hgva))]. now rewrite !ptw_read_txns_app, Hmode_reads, Hukte_reads.
Qed.
