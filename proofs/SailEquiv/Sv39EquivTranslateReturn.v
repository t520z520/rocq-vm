From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require SailBareTranslate Sv39Equiv.
From RocqVMProofs.SailEquiv Require Import SailRun SailEarlyReturn
  Sv39EquivPteRead Sv39EquivAddress Sv39EquivWalkBody Sv39EquivCanonical.

Import ListNotations Sv39EquivPteRead Sv39EquivAddress.
Open Scope Z_scope.
Existing Instance ST.Decidable_eq_Privilege.

Local Lemma s_stage_not_virtual vm_priv priv :
  sv39_permission_priv vm_priv priv ->
  (Instances.generic_eq priv ST.VirtualSupervisor ||
   Instances.generic_eq priv ST.VirtualUser)%bool = false.
Proof. intros []; reflexivity. Qed.

Local Lemma s_stage_not_shadow vm_access access :
  sv39_permission_access vm_access access ->
  Sail.is_shadow_stack_access access = ST.returnM false.
Proof. intros []; reflexivity. Qed.

Local Lemma validated_offset_eq (va : vaddr) :
  @subrange_vec_dec 39 (bv_extract 0 39 va) 11 0 = @subrange_vec_dec 64 va 11 0.
Proof.
  rewrite sail_sv39_validated_page_offset.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx, MachineWord.slice. rewrite MachineWord.cast_idx_refl.
  reflexivity.
Qed.

(** A successful S-stage translation returns the translated PPN concatenated
    with the original page offset. The wrapper carries through the endpoint
    and all effects of [translate], including a possible TLB fill. *)
Theorem sail_translate_stage_sv39_success_from_translate base size (va : vaddr)
    access priv s ram s' ram' asid vmid mxr do_sum table ppn pbmt
    t_asid t_vmid t_mxr t_sum t_table t_translate :
  sv39_va_canonical va = true ->
  sail_run (registers_and_pte_reads base size) (Sail.get_asid ST.S_Stage)
    (s, ram) asid (s, ram) t_asid ->
  sail_run (registers_and_pte_reads base size) (Sail.get_vmid ST.S_Stage)
    (s, ram) vmid (s, ram) t_vmid ->
  sail_run (registers_and_pte_reads base size) (Sail.get_mxr ST.S_Stage)
    (s, ram) mxr (s, ram) t_mxr ->
  sail_run (registers_and_pte_reads base size) (Sail.get_sum ST.S_Stage)
    (s, ram) do_sum (s, ram) t_sum ->
  sail_run (registers_and_pte_reads base size) (Sail.xatp_to_ppn ST.S_Stage)
    (s, ram) table (s, ram) t_table ->
  sail_run (registers_and_pte_reads base size)
    (Sail.translate 39 asid vmid table (va_vpn va) access priv mxr do_sum ST.S_Stage tt)
    (s, ram) (Values.Ok (ppn, pbmt, tt)) (s', ram') t_translate ->
  sail_run (registers_and_pte_reads base size)
    (@Sail.translate_stage 64 39 va access priv ST.S_Stage)
    (s, ram) (Values.Ok (sail_final_paddr ppn va, pbmt, tt)) (s', ram')
    (t_asid ++ t_vmid ++ t_mxr ++ t_sum ++ t_table ++ t_translate).
Proof.
  intros Hcanonical Hasid Hvmid Hmxr Hsum Htable Htranslate.
  assert (Htranslate' : sail_run (registers_and_pte_reads base size)
    (Sail.translate 39 asid vmid table
      (@subrange_vec_dec 39 (bv_extract 0 39 va) 38 12)
      access priv mxr do_sum ST.S_Stage tt)
    (s, ram) (Values.Ok (ppn, pbmt, tt)) (s', ram') t_translate).
  { now rewrite sail_sv39_validated_vpn. }
  unfold Sail.translate_stage.
  rewrite sail_sv39_validate_address, Hcanonical. cbn beta iota zeta.
  lazymatch goal with
  | |- sail_run _ (ST.Defs.bind (ST.Defs.assert_exp' ?flag ?msg) _) _ _ _ _ =>
    change flag with true;
    change (ST.Defs.assert_exp' true msg) with (ST.returnM (eq_refl : true = true))
  end.
  rewrite SailBareTranslate.bind_return. cbn beta.
  eapply sail_run_bind; [exact Hasid | cbn beta].
  eapply sail_run_bind; [exact Hvmid | cbn beta].
  eapply sail_run_bind; [exact Hmxr | cbn beta].
  eapply sail_run_bind; [exact Hsum | cbn beta].
  eapply sail_run_bind; [exact Htable | cbn beta].
  rewrite <- (app_nil_r t_translate).
  eapply sail_run_bind; [exact Htranslate' |].
  cbn beta iota.
  unfold sail_final_paddr, Sv39Equiv.Sv39Equiv.to_sail_word.
  change (Z.sub Sail.pagesize_bits 1) with 11.
  rewrite validated_offset_eq. constructor.
Qed.

Theorem sail_translate_vs_stage_sv39_stateful_from_stage base size va s ram s' ram'
    vm_priv priv access t_mode t_stage result :
  sv39_permission_priv vm_priv priv ->
  sail_run (registers_and_pte_reads base size) (Sail.satp_mode priv)
    (s, ram) ST.Sv39 (s, ram) t_mode ->
  sail_run (registers_and_pte_reads base size)
    (Sail.translate_stage 39 (Sail.bits_of_virtaddr va) access priv ST.S_Stage)
    (s, ram) result (s', ram') t_stage ->
  sail_run (registers_and_pte_reads base size) (Sail.translate_vs_stage va access priv)
    (s, ram) result (s', ram') (t_mode ++ t_stage).
Proof.
  intros Hpriv Hmode Hstage. unfold Sail.translate_vs_stage.
  rewrite (s_stage_not_virtual _ _ Hpriv). cbn iota.
  eapply sail_run_bind.
  - replace t_mode with (t_mode ++ []) at 1 by apply app_nil_r.
    eapply sail_run_bind; [exact Hmode | constructor].
  - exact Hstage.
Qed.

Theorem sail_translateAddr_sv39_success_from_vs_stage base size va s ram s' ram'
    vm_priv priv vm_access access pa pbmt t_mode t_ukte t_stage :
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  sail_run (registers_and_pte_reads base size) (Sail.satp_mode priv)
    (s, ram) ST.Sv39 (s, ram) t_mode ->
  sail_run (registers_and_pte_reads base size)
    (Sail.is_svukte_qualified access priv ST.Sv39) (s, ram) false (s, ram) t_ukte ->
  sail_run (registers_and_pte_reads base size) (Sail.translate_vs_stage va access priv)
    (s, ram) (Values.Ok (pa, pbmt, tt)) (s', ram') t_stage ->
  sail_run (registers_and_pte_reads base size) (Sail.translateAddr va access priv)
    (s, ram) (Values.Ok (ST.Physaddr pa, pbmt, tt)) (s', ram') (t_mode ++ t_ukte ++ t_stage).
Proof.
  intros Hpriv Haccess Hmode Hukte Hstage.
  unfold Sail.translateAddr. cbn beta zeta.
  rewrite (s_stage_not_virtual _ _ Hpriv). cbn iota.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hmode |].
  cbn beta.
  rewrite (s_stage_not_shadow _ _ Haccess), mr_lift_return, mr_bind_return.
  cbn beta iota zeta. rewrite mr_seq_return.
  unfold ST.Defs.and_boolM at 1.
  eapply run_lift_then_catch2; [intros; reflexivity | exact Hukte |].
  cbn beta iota zeta. rewrite mr_bind_returnm. cbn beta iota zeta.
  rewrite <- (app_nil_r t_stage).
  eapply run_lift_then_catch; [intros; reflexivity | exact Hstage | constructor].
Qed.

Corollary sail_translateAddr_sv39_success_from_stage base size (va : vaddr) s ram s' ram'
    vm_priv priv vm_access access pa pbmt t_mode t_ukte t_stage :
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  sail_run (registers_and_pte_reads base size) (Sail.satp_mode priv)
    (s, ram) ST.Sv39 (s, ram) t_mode ->
  sail_run (registers_and_pte_reads base size)
    (Sail.is_svukte_qualified access priv ST.Sv39) (s, ram) false (s, ram) t_ukte ->
  sail_run (registers_and_pte_reads base size) (@Sail.translate_stage 64 39 va access priv ST.S_Stage)
    (s, ram) (Values.Ok (pa, pbmt, tt)) (s', ram') t_stage ->
  sail_run (registers_and_pte_reads base size) (Sail.translateAddr (ST.Virtaddr va) access priv)
    (s, ram) (Values.Ok (ST.Physaddr pa, pbmt, tt)) (s', ram') (t_mode ++ t_ukte ++ t_mode ++ t_stage).
Proof.
  intros Hpriv Haccess Hmode Hukte Hstage.
  eapply sail_translateAddr_sv39_success_from_vs_stage;
    [exact Hpriv | exact Haccess | exact Hmode | exact Hukte |].
  eapply sail_translate_vs_stage_sv39_stateful_from_stage;
    [exact Hpriv | exact Hmode | exact Hstage].
Qed.
