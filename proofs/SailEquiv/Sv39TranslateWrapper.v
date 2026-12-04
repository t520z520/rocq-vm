From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From stdpp Require Import bitvector.definitions.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  Sv39EquivPteRead Sv39EquivWalkBody Sv39Equiv.

Import ListNotations Sv39EquivPteRead.
Open Scope Z_scope.
Existing Instance ST.Decidable_eq_Privilege.

Local Lemma s_stage_translate_not_virtual vm_priv priv :
  sv39_permission_priv vm_priv priv ->
  (Instances.generic_eq priv ST.VirtualSupervisor ||
   Instances.generic_eq priv ST.VirtualUser)%bool = false.
Proof. intros []; reflexivity. Qed.

Local Lemma s_stage_translate_not_shadow vm_access access :
  sv39_permission_access vm_access access ->
  Sail.is_shadow_stack_access access = ST.returnM false.
Proof. intros []; reflexivity. Qed.

(** The S-stage return arm shared by successful and faulting translations. *)
Definition s_stage_translate_result base size va access s ram
    (staged : Values.result (ST.xlenbits * ST.page_based_mem_type * unit) (ST.PTW_Error * unit))
    (result : Values.result (ST.physaddr * ST.page_based_mem_type * unit)
      (ST.ExceptionContext * unit)) tr : Prop :=
  match staged with
  | Values.Ok (pa, pbmt, ext) => result = Values.Ok (ST.Physaddr pa, pbmt, ext) /\ tr = []
  | Values.Err (fault, ext) =>
      exists context, result = Values.Err (context, ext) /\
        sail_run (registers_and_pte_reads base size)
          (Sail.build_exception_context va (Sail.zeros' 64) access fault ST.S_Stage)
          (s, ram) context (s, ram) tr
  end.

Theorem sail_translateAddr_s_stage_from_vs_stage base size va s ram vm_priv priv
    vm_access access t_mode t_ukte t_stage t_result staged result :
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  sail_run (registers_and_pte_reads base size) (Sail.satp_mode priv)
    (s, ram) ST.Sv39 (s, ram) t_mode ->
  sail_run (registers_and_pte_reads base size)
    (Sail.is_svukte_qualified access priv ST.Sv39) (s, ram) false (s, ram) t_ukte ->
  sail_run (registers_and_pte_reads base size) (Sail.translate_vs_stage va access priv)
    (s, ram) staged (s, ram) t_stage ->
  s_stage_translate_result base size va access s ram staged result t_result ->
  sail_run (registers_and_pte_reads base size) (Sail.translateAddr va access priv)
    (s, ram) result (s, ram) (t_mode ++ t_ukte ++ t_stage ++ t_result).
Proof.
  intros Hpriv Haccess Hmode Hukte Hstage Hresult.
  unfold Sail.translateAddr. cbn beta zeta.
  rewrite (s_stage_translate_not_virtual _ _ Hpriv).
  cbn iota.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hmode |].
  cbn beta.
  rewrite (s_stage_translate_not_shadow _ _ Haccess), mr_lift_return, mr_bind_return.
  cbn beta iota zeta. rewrite mr_seq_return.
  unfold ST.Defs.and_boolM at 1.
  eapply run_lift_then_catch2; [intros; reflexivity | exact Hukte |].
  cbn beta iota zeta. rewrite mr_bind_returnm. cbn beta iota zeta.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hstage |].
  cbn beta.
  destruct staged as [[[pa pbmt] ext]|[fault ext]]; cbn beta iota zeta.
  - destruct Hresult as [-> ->]. constructor.
  - destruct Hresult as [context [-> Hcontext]].
    rewrite <- (app_nil_r t_result).
    eapply run_lift_then_catch; [intros; reflexivity|exact Hcontext|].
    constructor.
Qed.

Theorem sail_translate_vs_stage_sv39_from_stage base size va s ram vm_priv priv access
    t_mode t_stage result :
  sv39_permission_priv vm_priv priv ->
  sail_run (registers_and_pte_reads base size) (Sail.satp_mode priv)
    (s, ram) ST.Sv39 (s, ram) t_mode ->
  sail_run (registers_and_pte_reads base size)
    (Sail.translate_stage 39 (Sail.bits_of_virtaddr va) access priv ST.S_Stage)
    (s, ram) result (s, ram) t_stage ->
  sail_run (registers_and_pte_reads base size) (Sail.translate_vs_stage va access priv)
    (s, ram) result (s, ram) (t_mode ++ t_stage).
Proof.
  intros Hpriv Hmode Hstage. unfold Sail.translate_vs_stage.
  rewrite (s_stage_translate_not_virtual _ _ Hpriv). cbn iota.
  eapply sail_run_bind.
  - replace t_mode with (t_mode ++ []) at 1 by apply app_nil_r.
    eapply sail_run_bind; [exact Hmode|constructor].
  - exact Hstage.
Qed.

(** A failed walk leaves the TLB-miss path before any PTE update or TLB fill. *)
Theorem sail_translate_tlb_miss_sv39_fault base size asid vmid table vpn access priv
    mxr do_sum s ram fault tr :
  sail_run (registers_and_pte_reads base size)
    (Sail.pt_walk 39 vpn access priv mxr do_sum table 2 false ST.S_Stage tt)
    (s, ram) (Values.Err (fault, tt)) (s, ram) tr ->
  sail_run (registers_and_pte_reads base size)
    (Sail.translate_TLB_miss 39 asid vmid table vpn access priv mxr do_sum ST.S_Stage tt)
    (s, ram) (Values.Err (fault, tt)) (s, ram) tr.
Proof.
  intro Hwalk. unfold Sail.translate_TLB_miss.
  rewrite <- (app_nil_r tr).
  eapply sail_run_bind; [exact Hwalk|constructor].
Qed.

Theorem sail_translate_sv39_fault_from_tlb_miss base size asid vmid table vpn access priv
    mxr do_sum s ram fault t_lookup t_event t_walk :
  sail_run (registers_and_pte_reads base size)
    (Sail.lookup_TLB 39 asid vmid vpn ST.S_Stage)
    (s, ram) None (s, ram) t_lookup ->
  sail_run (registers_and_pte_reads base size) (Sail.generate_event ST.EV_TLB_MISS)
    (s, ram) tt (s, ram) t_event ->
  sail_run (registers_and_pte_reads base size)
    (Sail.pt_walk 39 vpn access priv mxr do_sum table 2 false ST.S_Stage tt)
    (s, ram) (Values.Err (fault, tt)) (s, ram) t_walk ->
  sail_run (registers_and_pte_reads base size)
    (Sail.translate 39 asid vmid table vpn access priv mxr do_sum ST.S_Stage tt)
    (s, ram) (Values.Err (fault, tt)) (s, ram) (t_lookup ++ t_event ++ t_walk).
Proof.
  intros Hlookup Hevent Hwalk. unfold Sail.translate.
  eapply sail_run_bind; [exact Hlookup|].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hevent|].
  now apply sail_translate_tlb_miss_sv39_fault.
Qed.

Local Lemma sv39_pte_a_zero (pte : word64) :
  @eq_vec 1 (Sail._get_PTE_Flags_A (Sv39Equiv.pte_flags_of_word64 pte)) ('b"0") =
    negb (pte_A pte).
Proof.
  unfold Sv39Equiv.pte_flags_of_word64, Sail.Mk_PTE_Flags, Sail._get_PTE_Flags_A,
    Sv39Equiv.to_sail_word.
  rewrite Sv39Equiv.slice_pte_flags, Sv39Equiv.slice_bit6_8, Sv39Equiv.sail_zero_test_bit.
  rewrite Sv39Equiv.bv_bit_extract_low by lia. reflexivity.
Qed.

Local Lemma sv39_pte_d_zero (pte : word64) :
  @eq_vec 1 (Sail._get_PTE_Flags_D (Sv39Equiv.pte_flags_of_word64 pte)) ('b"0") =
    negb (pte_D pte).
Proof.
  unfold Sv39Equiv.pte_flags_of_word64, Sail.Mk_PTE_Flags, Sail._get_PTE_Flags_D,
    Sv39Equiv.to_sail_word.
  rewrite Sv39Equiv.slice_pte_flags, Sv39Equiv.slice_bit7_8, Sv39Equiv.sail_zero_test_bit.
  rewrite Sv39Equiv.bv_bit_extract_low by lia. reflexivity.
Qed.

(** The exported Svade profile reports missing A/D bits as a page fault. *)
Theorem sail_sv39_ad_check addr vm_access access (pte : word64) :
  sv39_permission_access vm_access access ->
  Sail.update_and_write_pte addr 8 pte access ST.S_Stage tt =
    ST.returnM (if pte_A pte && (match vm_access with
          | AccStore | AccAMO => pte_D pte
          | _ => true
          end)
        then Values.Ok None
        else Values.Err (ST.PTW_PTE_Needs_Update tt)).
Proof.
  intro Haccess.
  assert (Hhw : Sail.hw_updates_pte ST.S_Stage = ST.returnM false) by reflexivity.
  destruct addr.
  unfold Sail.update_and_write_pte, Sail.update_PTE_Bits.
  cbn beta zeta. rewrite ?Hhw.
  destruct Haccess;
    destruct (pte_A pte) eqn:HA; destruct (pte_D pte) eqn:HD;
    try reflexivity.
  all: repeat match goal with
       | |- context [@eq_vec 1 (Sail._get_PTE_Flags_A ?flags) ?zero] =>
         replace (@eq_vec 1 (Sail._get_PTE_Flags_A flags) zero) with (negb (pte_A pte))
           by (symmetry; exact (sv39_pte_a_zero pte))
       | |- context [@eq_vec 1 (Sail._get_PTE_Flags_D ?flags) ?zero] =>
         replace (@eq_vec 1 (Sail._get_PTE_Flags_D flags) zero) with (negb (pte_D pte))
           by (symmetry; exact (sv39_pte_d_zero pte))
       end.
  all: rewrite ?HA, ?HD; reflexivity.
Qed.

Local Lemma s_stage_bind_return {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.

Theorem sail_translate_stage_sv39_fault_from_translate base size (addr : word64)
    (validated : mword 39) access priv s ram asid vmid mxr do_sum table fault
    t_asid t_vmid t_mxr t_sum t_table t_translate :
  @Sail.translate_validate_address 64 addr 39 ST.S_Stage = Values.Ok validated ->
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
    (Sail.translate 39 asid vmid table (@subrange_vec_dec 39 validated 38 12)
      access priv mxr do_sum ST.S_Stage tt)
    (s, ram) (Values.Err (fault, tt)) (s, ram) t_translate ->
  sail_run (registers_and_pte_reads base size)
    (@Sail.translate_stage 64 39 addr access priv ST.S_Stage)
    (s, ram) (Values.Err (fault, tt)) (s, ram)
    (t_asid ++ t_vmid ++ t_mxr ++ t_sum ++ t_table ++ t_translate).
Proof.
  intros Hvalid Hasid Hvmid Hmxr Hsum Htable Htranslate.
  unfold Sail.translate_stage. rewrite Hvalid. cbn beta iota zeta.
  lazymatch goal with
  | |- sail_run _ (ST.Defs.bind (ST.Defs.assert_exp' ?flag ?msg) _) _ _ _ _ =>
    change flag with true;
    change (ST.Defs.assert_exp' true msg) with (ST.returnM (eq_refl : true = true))
  end.
  rewrite s_stage_bind_return. cbn beta.
  eapply sail_run_bind; [exact Hasid|cbn beta].
  eapply sail_run_bind; [exact Hvmid|cbn beta].
  eapply sail_run_bind; [exact Hmxr|cbn beta].
  eapply sail_run_bind; [exact Hsum|cbn beta].
  eapply sail_run_bind; [exact Htable|cbn beta].
  rewrite <- (app_nil_r t_translate).
  eapply sail_run_bind; [exact Htranslate|constructor].
Qed.

Theorem sail_translate_tlb_miss_sv39_ad_fault base size asid vmid table vpn access priv
    vm_access mxr do_sum s ram (out : ST.PTW_Output 39) tr :
  sv39_permission_access vm_access access ->
  (pte_A (ST.PTW_Output_pte out) = false \/
   vm_access = AccStore /\ pte_D (ST.PTW_Output_pte out) = false) ->
  sail_run (registers_and_pte_reads base size)
    (Sail.pt_walk 39 vpn access priv mxr do_sum table 2 false ST.S_Stage tt)
    (s, ram) (Values.Ok (out, tt)) (s, ram) tr ->
  sail_run (registers_and_pte_reads base size)
    (Sail.translate_TLB_miss 39 asid vmid table vpn access priv mxr do_sum ST.S_Stage tt)
    (s, ram) (Values.Err (ST.PTW_PTE_Needs_Update tt, tt)) (s, ram) tr.
Proof.
  intros Haccess Hbad Hwalk.
  pose proof (sail_sv39_ad_check (ST.PTW_Output_pteAddr out)
    vm_access access (ST.PTW_Output_pte out) Haccess) as Hcheck.
  assert (Hneed : (pte_A (ST.PTW_Output_pte out) &&
    match vm_access with
    | AccStore | AccAMO => pte_D (ST.PTW_Output_pte out)
    | _ => true
    end)%bool = false).
  { destruct Hbad as [HA | [-> HD]]; [now rewrite HA|now rewrite HD, Bool.andb_false_r]. }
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
