(** * Store-conditional PMA policy for aligned W8 RAM accesses *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailScalarPhysicalBus ScalarAccessSailPma ScalarAccessBootPma
  ScalarAccessBareTranslation PmpEquiv ScalarAccessPmaRangeComposition
  BoardMmioTrace ScalarAccessPaging ScalarAccessBoardLrPma.

Open Scope Z_scope.
Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Local Lemma scalar_sc_pma_assert_true msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

(** With a successful conditional access, Sail requires writable PMA and a
    reservability mode other than [RsrvNone]. Aligned accesses are indivisible
    and return the same [CannotSplit, 0] descriptor as LR.D. *)
Theorem sail_sc_pma_check_selected s (pa : paddr) width aq rl region :
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) width = Some region ->
  Sail.is_aligned_paddr (ST.Physaddr pa) width = true ->
  ST.PMA_writable (ST.PMA_Region_attributes region) = true ->
  Instances.generic_neq (EqDecision0 := ST.Decidable_eq_Reservability)
    (ST.PMA_reservability (ST.PMA_Region_attributes region))
    ST.RsrvNone = true ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr pa) width
      (ST.StoreConditional (aq, rl, ST.Data)) ST.PBMT_PMA true)
    s (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) s trace.
Proof.
  intros Hselected Haligned Hwritable Hreservable.
  assert (Hmag : Sail.mag_pma_check (ST.PMA_Region_attributes region)
      (ST.StoreConditional (aq, rl, ST.Data)) (ST.Physaddr pa) width =
      ST.returnM (Values.Ok (ST.CannotSplit, 0))).
  { unfold Sail.mag_pma_check. cbn [Sail.is_mag_applicable_access].
    rewrite Haligned. reflexivity. }
  unfold Sail.pmaCheck. eexists. eapply run_lift_then_catch.
  - intros. reflexivity.
  - econstructor; [reflexivity | constructor].
  - rewrite Hselected. destruct region as [base size attributes include].
    cbn beta iota zeta. cbn [Sail.override_PMA].
    change (ST.PMA_writable attributes = true) in Hwritable.
    change (Instances.generic_neq (EqDecision0 := ST.Decidable_eq_Reservability)
      (ST.PMA_reservability attributes) ST.RsrvNone = true) in Hreservable.
    change (Sail.mag_pma_check attributes
      (ST.StoreConditional (aq, rl, ST.Data)) (ST.Physaddr pa) width =
      ST.returnM (Values.Ok (ST.CannotSplit, 0))) in Hmag.
    rewrite scalar_sc_pma_assert_true, mr_lift_return.
    rewrite mr_bind_return. cbn beta iota zeta.
    rewrite Hwritable, Hreservable. cbn [andb].
    rewrite mr_bind_return. cbn beta iota zeta.
    rewrite Hmag, mr_lift_return, mr_bind_return. constructor.
Qed.

Theorem scalar_sail_sc_w8_pma_at_ram_base s :
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr scalar_lr_ram_base_pa) 8
      (ST.StoreConditional (false, false, ST.Data)) ST.PBMT_PMA true)
    s (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) s trace.
Proof.
  intro Htable.
  destruct (Sail.matching_pma_region
      (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
      (ST.Physaddr scalar_lr_ram_base_pa) 8) as [region|] eqn:Hselected.
  2: { rewrite Htable in Hselected. unfold scalar_lr_ram_base_pa,
        sail_rva20s64_pma_regions in Hselected. vm_compute in Hselected. discriminate. }
  pose proof Hselected as Hselected_table. rewrite Htable in Hselected_table.
  unfold scalar_lr_ram_base_pa, sail_rva20s64_pma_regions in Hselected_table.
  vm_compute in Hselected_table. injection Hselected_table as Hregion.
  assert (Haligned : Sail.is_aligned_paddr (ST.Physaddr scalar_lr_ram_base_pa) 8 = true).
  { unfold Sail.is_aligned_paddr, scalar_lr_ram_base_pa. vm_compute. reflexivity. }
  assert (Hwritable : ST.PMA_writable (ST.PMA_Region_attributes region) = true).
  { rewrite <- Hregion. vm_compute. reflexivity. }
  assert (Hreservable : Instances.generic_neq
      (EqDecision0 := ST.Decidable_eq_Reservability)
      (ST.PMA_reservability (ST.PMA_Region_attributes region)) ST.RsrvNone = true).
  { rewrite <- Hregion. vm_compute. reflexivity. }
  destruct (sail_sc_pma_check_selected s scalar_lr_ram_base_pa 8 false false region
    Hselected Haligned Hwritable Hreservable) as [trace Hrun].
  now exists trace.
Qed.

(** The generated physical policy checks PMP first, then delegates to PMA. *)
Theorem sail_sc_phys_access_check_success {S} (handle : effect_handler_on S)
    (pa : ST.physaddr) width aq rl priv state info tpmp tpma :
  sail_run handle
    (Sail.pmpCheck pa width (ST.StoreConditional (aq, rl, ST.Data)) priv)
    state None state tpmp ->
  sail_run handle
    (Sail.pmaCheck pa width (ST.StoreConditional (aq, rl, ST.Data)) ST.PBMT_PMA true)
    state (Values.Ok info) state tpma ->
  exists trace, sail_run handle
    (Sail.phys_access_check (ST.StoreConditional (aq, rl, ST.Data)) ST.PBMT_PMA
      priv pa width true)
    state (Values.Ok info) state trace.
Proof.
  intros Hpmp Hpma. unfold Sail.phys_access_check.
  exists (tpmp ++ tpma). eapply sail_run_bind; [exact Hpmp|].
  cbn beta iota zeta.
  exact Hpma.
Qed.

(** Source RAM supports W8 SC: [AccStore] checks writable and LRSC
    capability. This concrete base address is the shared source/Sail anchor. *)
Theorem scalar_source_sc_w8_ram_base :
  pma_check_access sail_rva20s64_platform scalar_lr_ram_base_pa W8
    AccStore true false = Some pma_ram_attrs.
Proof. vm_compute. reflexivity. Qed.
