(** * Successful generated PMA checks for aligned LoadReserved *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailScalarPhysicalBus ScalarAccessSailPma ScalarAccessBootPma ScalarAccessBareTranslation PmpEquiv
  ScalarAccessPmaRangeComposition BoardMmioTrace ScalarAccessPaging.

Open Scope Z_scope.

Definition scalar_lr_ram_base_pa : paddr := Z_to_bv 64 0x80000000.

Local Lemma scalar_lr_pma_assert_true msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

(** In Sail, aligned LoadReserved uses the indivisible PMA path and returns
    CannotSplit at granule exponent zero. Readability and a non-None
    reservability field are exactly the successful PMA permissions. *)
Theorem sail_lr_pma_check_selected s (pa : paddr) width aq rl region :
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) width = Some region ->
  Sail.is_aligned_paddr (ST.Physaddr pa) width = true ->
  ST.PMA_readable (ST.PMA_Region_attributes region) = true ->
  Instances.generic_neq (EqDecision0 := ST.Decidable_eq_Reservability)
    (ST.PMA_reservability (ST.PMA_Region_attributes region))
    ST.RsrvNone = true ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr pa) width
      (ST.LoadReserved (aq, rl, ST.Data)) ST.PBMT_PMA true)
    s (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) s trace.
Proof.
  intros Hselected Haligned Hreadable Hreservable.
  assert (Hmag : Sail.mag_pma_check (ST.PMA_Region_attributes region)
      (ST.LoadReserved (aq, rl, ST.Data)) (ST.Physaddr pa) width =
      ST.returnM (Values.Ok (ST.CannotSplit, 0))).
  { unfold Sail.mag_pma_check. cbn [Sail.is_mag_applicable_access].
    rewrite Haligned. reflexivity. }
  unfold Sail.pmaCheck. eexists. eapply run_lift_then_catch.
  - intros. reflexivity.
  - econstructor; [reflexivity | constructor].
  - rewrite Hselected. destruct region as [base size attributes include].
    cbn beta iota zeta. cbn [Sail.override_PMA].
    change (ST.PMA_readable attributes = true) in Hreadable.
    change (Instances.generic_neq (EqDecision0 := ST.Decidable_eq_Reservability)
      (ST.PMA_reservability attributes) ST.RsrvNone = true) in Hreservable.
    change (Sail.mag_pma_check attributes
      (ST.LoadReserved (aq, rl, ST.Data)) (ST.Physaddr pa) width =
      ST.returnM (Values.Ok (ST.CannotSplit, 0))) in Hmag.
    rewrite scalar_lr_pma_assert_true, mr_lift_return.
    rewrite mr_bind_return. cbn beta iota zeta.
    rewrite Hreadable, Hreservable. cbn [andb].
    rewrite mr_bind_return. cbn beta iota zeta.
    rewrite Hmag, mr_lift_return, mr_bind_return. constructor.
Qed.

Theorem sail_lr_pma_priority_success {S} (handle : effect_handler_on S)
    access pbmt priv addr width state info trace :
  sail_run handle (Sail.pmaCheck addr width access pbmt true)
    state (Values.Ok info) state trace ->
  exists combined_trace,
    sail_run handle (Sail.check_pma_with_pmp_priority access pbmt priv addr width true)
      state (Values.Ok info) state combined_trace.
Proof.
  intro Hpma. exists (trace ++ []). unfold Sail.check_pma_with_pmp_priority.
  eapply sail_run_bind; [exact Hpma |]. cbn beta iota zeta. constructor.
Qed.

Theorem scalar_sail_lr_w8_pma_at_ram_base s :
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr scalar_lr_ram_base_pa) 8
      (ST.LoadReserved (false, false, ST.Data)) ST.PBMT_PMA true)
    s (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) s trace.
Proof.
  intro Htable.
  destruct (Sail.matching_pma_region
      (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
      (ST.Physaddr scalar_lr_ram_base_pa) 8) as [region|] eqn:Hselected.
  2: { rewrite Htable in Hselected. unfold scalar_lr_ram_base_pa,
        sail_rva20s64_pma_regions in Hselected. vm_compute in Hselected. discriminate. }
  pose proof Hselected as Hselected_table.
  rewrite Htable in Hselected_table.
  unfold scalar_lr_ram_base_pa, sail_rva20s64_pma_regions in Hselected_table.
  vm_compute in Hselected_table. injection Hselected_table as Hregion.
  assert (Haligned : Sail.is_aligned_paddr (ST.Physaddr scalar_lr_ram_base_pa) 8 = true).
  { unfold Sail.is_aligned_paddr, scalar_lr_ram_base_pa. vm_compute. reflexivity. }
  assert (Hreadable : ST.PMA_readable (ST.PMA_Region_attributes region) = true).
  { rewrite <- Hregion. vm_compute. reflexivity. }
  assert (Hreservable : Instances.generic_neq
      (EqDecision0 := ST.Decidable_eq_Reservability)
      (ST.PMA_reservability (ST.PMA_Region_attributes region)) ST.RsrvNone = true).
  { rewrite <- Hregion. vm_compute. reflexivity. }
  destruct (sail_lr_pma_check_selected s scalar_lr_ram_base_pa 8 false false region
    Hselected Haligned Hreadable Hreservable) as [trace Hrun].
  now exists trace.
Qed.

Corollary scalar_sail_lr_w8_check_pma_at_ram_base s priv :
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.check_pma_with_pmp_priority (ST.LoadReserved (false, false, ST.Data))
      ST.PBMT_PMA priv (ST.Physaddr scalar_lr_ram_base_pa) 8 true)
    s (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) s trace.
Proof.
  intro Htable.
  destruct (scalar_sail_lr_w8_pma_at_ram_base s Htable) as (tpma & Hpma).
  exact (sail_lr_pma_priority_success (with_registers reject_effects)
    (ST.LoadReserved (false, false, ST.Data)) ST.PBMT_PMA priv
    (ST.Physaddr scalar_lr_ram_base_pa) 8 s
    (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0) tpma Hpma).
Qed.

Corollary scalar_sail_physical_lr_w8_check_pma_at_ram_base `{FloatOps}
    bcfg s mem priv :
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  exists trace, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.check_pma_with_pmp_priority (ST.LoadReserved (false, false, ST.Data))
      ST.PBMT_PMA priv (ST.Physaddr scalar_lr_ram_base_pa) 8 true)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0))
    (s, mem) trace.
Proof.
  intro Htable.
  destruct (scalar_sail_lr_w8_check_pma_at_ram_base s priv Htable) as (tr & Hrun).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg mem _ _ _ _ _ _ Hrun) as Hphysical.
  now exists tr.
Qed.

(** The source platform classifies RAM LR.W/LR.D as an AccLoad LRSC
    transaction, so the existing source policy requires both readable RAM
    and its LRSC capability. *)
Theorem scalar_source_ram_lrsc_pma pa w :
  range_contains 0x80000000 0x80000000 pa w = true ->
  pma_check_access sail_rva20s64_platform pa w AccLoad true false = Some pma_ram_attrs.
Proof.
  intro Hrange. unfold pma_check_access, pma_check_range.
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    unfold range_contains in Hrange. apply bool_decide_eq_true_1 in Hrange.
    destruct Hrange as [Hlo Hhi].
    destruct w; unfold width_bytes_Z, width_bytes in Hhi; cbn in Hhi;
      unfold physaddr_bits; cbn; lia. }
  rewrite Hvalid. unfold lookup_pma, sail_rva20s64_platform, mkPlatformConfig.
  cbn [cfg_regions].
  destruct (pma_region_contains
    (mkPMARegion (Z_to_bv 64 0x1000) 0x1000 pma_rom_attrs) pa (width_bytes_Z w)) eqn:Hrom.
  - exfalso. unfold pma_region_contains in Hrom. apply bool_decide_eq_true in Hrom.
    destruct Hrom as [Hromlo Hromhi]. cbn [pma_base pma_size] in Hromlo, Hromhi.
    destruct w; unfold width_bytes_Z, width_bytes in Hromhi; cbn in Hromhi.
    all: rewrite Z_to_bv_unsigned in Hromlo, Hromhi.
    all: replace (bv_wrap 64 4096) with 4096 in Hromlo, Hromhi by (vm_compute; reflexivity).
    all: unfold range_contains in Hrange.
    all: apply bool_decide_eq_true_1 in Hrange as [Hlo _].
    all: lia.
  - destruct (pma_region_contains
      (mkPMARegion (Z_to_bv 64 0x02000000) 0x10000000 pma_mmio_attrs)
      pa (width_bytes_Z w)) eqn:Hmmio.
    + exfalso. unfold pma_region_contains in Hmmio.
      apply bool_decide_eq_true in Hmmio. destruct Hmmio as [Hmmlo Hmmhi].
      destruct w; unfold width_bytes_Z, width_bytes in Hmmhi; cbn in Hmmhi.
      all: cbn [pma_base pma_size] in Hmmlo, Hmmhi.
      all: rewrite Z_to_bv_unsigned in Hmmlo, Hmmhi.
      all: replace (bv_wrap 64 33554432) with 33554432 in Hmmlo, Hmmhi by (vm_compute; reflexivity).
      all: unfold range_contains in Hrange.
      all: apply bool_decide_eq_true_1 in Hrange as [Hlo _].
      all: lia.
    + destruct (pma_region_contains
        (mkPMARegion (Z_to_bv 64 0x80000000) 0x80000000 pma_ram_attrs)
        pa (width_bytes_Z w)) eqn:Hram.
      * cbn [pma_attrs pma_readable pma_lrsc_supported]. reflexivity.
      * exfalso. unfold pma_region_contains in Hram.
        apply bool_decide_eq_false_1 in Hram. apply Hram.
        unfold range_contains in Hrange.
        apply bool_decide_eq_true_1 in Hrange as [Hlo Hhi]. split.
        -- cbn [pma_base]. rewrite Z_to_bv_unsigned.
           replace (bv_wrap 64 2147483648) with 2147483648 by (vm_compute; reflexivity).
           exact Hlo.
        -- cbn [pma_base pma_size]. rewrite Z_to_bv_unsigned.
           replace (bv_wrap 64 2147483648) with 2147483648 by (vm_compute; reflexivity).
           exact Hhi.
Qed.

(** Identity translation is unchanged for the physical load-reserved access;
    this is the data-translation run used in the Bare case. *)
Theorem scalar_sail_bare_lr_translation cfg cs priv s mem pa aq rl :
  scalar_paging_registers cs priv s ->
  translation_active cs priv = false ->
  exists trace, sail_run (sail_scalar_physical_effects cfg)
    (Sail.translateAddr (ST.Virtaddr pa)
      (ST.LoadReserved (aq, rl, ST.Data)) (pmp_sail_priv priv))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s, mem) trace.
Proof.
  intros Hprofile Hbare.
  exact (sail_scalar_translate_bare cfg cs priv pa
    (ST.LoadReserved (aq, rl, ST.Data)) s mem Hprofile Hbare eq_refl).
Qed.
