(** * One-hart concrete board boundary after generated reset and PMA install *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Hart CSR Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge HartStateEquiv FenceEquiv
  PCBridge XRegBridge ActualResetRHart ScalarAccessActualResetCache ScalarAccessDirectTranslationCache
  MachineRegisterEquiv ClockBridge
  ScalarAccessBoardBoundary ScalarAccessSourceBoardMacro ScalarAccessBoardTranslationProfile ScalarAccessBoardControls
  ScalarAccessBoardSoftwareMip ScalarAccessBoardCachePostlude ScalarAccessUpdateMip SailBoardInputs ClintEquiv_Profile SigEquiv
  InitHartEquiv ScalarAccessBootPma IrqEquivSelect IrqEquivSourceMipBridge SailIrqUpdate.

Import ListNotations.
Open Scope Z_scope.
Local Opaque ActualResetRHart.actual_reset_final.

Definition scalar_actual_reset_board_state (ram_size : Z) : ST.regstate :=
  ST.register_set (ST.R_list_PMA_Region ST.pma_regions) sail_rva20s64_pma_regions
    (ST.register_set (ST.R_option_bitvector_64 ST.htif_tohost_base) None
      (ST.register_set SailIrqUpdate.r_mip SailIrqUpdate.sail_zero64
        (ST.register_set SailIrqUpdate.r_msip (Z_to_bv 32 0)
          (ST.register_set SailIrqUpdate.r_mtimecmp
            (clint_get_mtimecmp init_clint_state 0)
            (ST.register_set SailIrqUpdate.r_mtime (clint_mtime init_clint_state)
              (ST.register_set (ST.R_bitvector_1 ST.sig_msip) (Z_to_bv 1 0)
                (ST.register_set (ST.R_bitvector_1 ST.sig_meip) (Z_to_bv 1 0)
                  (ST.register_set (ST.R_bitvector_1 ST.sig_seip) (Z_to_bv 1 0)
                    (ST.register_set (ST.R_bitvector_1 ST.sig_ssip) (Z_to_bv 1 0)
                      ActualResetRHart.actual_reset_final))))))))).

Local Lemma scalar_actual_reset_board_state_frame ram_size r :
  (forall r', In r' [ST.R_list_PMA_Region ST.pma_regions;
    ST.R_option_bitvector_64 ST.htif_tohost_base; SailIrqUpdate.r_mip;
    SailIrqUpdate.r_msip; SailIrqUpdate.r_mtimecmp; SailIrqUpdate.r_mtime;
    ST.R_bitvector_1 ST.sig_msip; ST.R_bitvector_1 ST.sig_meip;
    ST.R_bitvector_1 ST.sig_seip; ST.R_bitvector_1 ST.sig_ssip] -> r <> r') ->
  ST.register_lookup r (scalar_actual_reset_board_state ram_size) =
    ST.register_lookup r ActualResetRHart.actual_reset_final.
Proof.
  intro Hneq. set (reset := ActualResetRHart.actual_reset_final).
  change (ST.register_lookup r
    (ST.register_set (ST.R_list_PMA_Region ST.pma_regions) sail_rva20s64_pma_regions
      (ST.register_set (ST.R_option_bitvector_64 ST.htif_tohost_base) None
        (ST.register_set SailIrqUpdate.r_mip SailIrqUpdate.sail_zero64
          (ST.register_set SailIrqUpdate.r_msip (Z_to_bv 32 0)
            (ST.register_set SailIrqUpdate.r_mtimecmp
              (clint_get_mtimecmp init_clint_state 0)
              (ST.register_set SailIrqUpdate.r_mtime (clint_mtime init_clint_state)
                (ST.register_set (ST.R_bitvector_1 ST.sig_msip) (Z_to_bv 1 0)
                  (ST.register_set (ST.R_bitvector_1 ST.sig_meip) (Z_to_bv 1 0)
                    (ST.register_set (ST.R_bitvector_1 ST.sig_seip) (Z_to_bv 1 0)
                      (ST.register_set (ST.R_bitvector_1 ST.sig_ssip) (Z_to_bv 1 0)
                        reset)))))))))) = ST.register_lookup r reset).
  repeat rewrite register_lookup_set_other by
    (apply register_beq_false_of_neq; apply Hneq; simpl; intuition congruence).
  reflexivity.
Qed.

Local Lemma scalar_actual_reset_board_xreg_lookup ram_size r x :
  sail_xreg r = Some x ->
  ST.register_lookup (ST.R_bitvector_64 x) (scalar_actual_reset_board_state ram_size) =
    ST.register_lookup (ST.R_bitvector_64 x) ActualResetRHart.actual_reset_final.
Proof.
  intro Hx. apply scalar_actual_reset_board_state_frame.
  intros r' Hr'. pose proof (sail_xreg_ordinal_range r x Hx) as Hrange.
  simpl in Hr'.
  destruct Hr' as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]].
  all: subst r'; try discriminate.
  all: intro Heq; inversion Heq; subst x;
    cbn [ST.num_of_register_bitvector_64] in Hrange; lia.
Qed.

Local Lemma scalar_actual_reset_board_freg_lookup ram_size r :
  ST.register_lookup (ST.R_bitvector_64 (sail_freg r))
      (scalar_actual_reset_board_state ram_size) =
    ST.register_lookup (ST.R_bitvector_64 (sail_freg r))
      ActualResetRHart.actual_reset_final.
Proof.
  apply scalar_actual_reset_board_state_frame.
  intros r' Hr'. pose proof (sail_freg_num_range r) as Hrange. simpl in Hr'.
  destruct Hr' as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]].
  all: subst r'; try discriminate.
  all: intro Heq; injection Heq as Hreg;
    pose proof (f_equal ST.num_of_register_bitvector_64 Hreg) as Hnum;
    cbn [ST.num_of_register_bitvector_64] in Hnum;
    rewrite Hnum in Hrange; lia.
Qed.

Local Lemma scalar_actual_reset_board_R_hart ram_size :
  R_hart (init_hart_state ActualResetRHart.reset_pc ActualResetRHart.reset_dtb 0)
    (scalar_actual_reset_board_state ram_size).
Proof.
  pose proof ActualResetRHart.actual_reset_establishes_full_R_hart as Hreset.
  destruct Hreset as [Hpc Hx Hpriv Hmc Hsc Hme Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  constructor.
  - unfold R_pc, sail_pc, scalar_actual_reset_board_state in *.
    repeat rewrite register_lookup_set_other by (vm_compute; reflexivity).
    exact Hpc.
  - unfold R_xregs in *. intro r. unfold sail_xread.
    destruct (sail_xreg r) as [x|] eqn:Hxreg.
    + rewrite (scalar_actual_reset_board_xreg_lookup ram_size r x Hxreg).
      pose proof (Hx r) as Hxr. unfold sail_xread in Hxr.
      rewrite Hxreg in Hxr. exact Hxr.
    + pose proof (Hx r) as Hxr. unfold sail_xread in Hxr.
      rewrite Hxreg in Hxr. exact Hxr.
  - unfold R_privilege, scalar_actual_reset_board_state in *.
    repeat rewrite register_lookup_set_other by (vm_compute; reflexivity).
    exact Hpriv.
  - destruct Hmc as [Hmisa Hms Hmie Hmideleg Hmedeleg Hmtvec Hmepc Hmcause Hmtval].
    unfold scalar_actual_reset_board_state. constructor;
      try (repeat rewrite register_lookup_set_other by (vm_compute; reflexivity)); assumption.
  - destruct Hsc as [Hstvec Hsscratch Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg Hstimecmp].
    unfold scalar_actual_reset_board_state. constructor;
      try (repeat rewrite register_lookup_set_other by (vm_compute; reflexivity)); assumption.
  - destruct Hme as [Hmscratch Hmcounteren Hmcountinhibit Hmenvcfg].
    unfold scalar_actual_reset_board_state. constructor;
      try (repeat rewrite register_lookup_set_other by (vm_compute; reflexivity)); assumption.
  - destruct Hcnt as [Hcy Hir]. unfold scalar_actual_reset_board_state. constructor;
      repeat rewrite register_lookup_set_other by (vm_compute; reflexivity); assumption.
  - unfold R_counter_inhibit, scalar_actual_reset_board_state in *.
    repeat rewrite register_lookup_set_other by (vm_compute; reflexivity).
    exact Hci.
  - intro r. unfold R_fregs, sail_fread in *. rewrite Hfr.
    rewrite scalar_actual_reset_board_freg_lookup. reflexivity.
  - unfold R_fcsr, scalar_actual_reset_board_state in *.
    repeat rewrite register_lookup_set_other by (vm_compute; reflexivity).
    exact Hfcsr.
  - destruct Hpmp as [Hcfg Haddr]. constructor; intro i.
    + unfold sail_pmpcfg_at, scalar_actual_reset_board_state in *.
      repeat rewrite register_lookup_set_other by (vm_compute; reflexivity).
      exact (Hcfg i).
    + unfold sail_pmpaddr_at, scalar_actual_reset_board_state in *.
      repeat rewrite register_lookup_set_other by (vm_compute; reflexivity).
      exact (Haddr i).
  - unfold R_wait, sail_hart_state, scalar_actual_reset_board_state in *.
    repeat rewrite register_lookup_set_other by (vm_compute; reflexivity).
    exact Hwait.
  - destruct Hb as [Hsb Htrig Hev Help]. constructor.
    + exact Hsb.
    + unfold scalar_actual_reset_board_state. repeat rewrite register_lookup_set_other by (vm_compute; reflexivity). exact Htrig.
    + unfold scalar_actual_reset_board_state. repeat rewrite register_lookup_set_other by (vm_compute; reflexivity). exact Hev.
    + unfold scalar_actual_reset_board_state. repeat rewrite register_lookup_set_other by (vm_compute; reflexivity). exact Help.
Qed.

Local Lemma scalar_actual_reset_board_cache ram_size :
  R_scalar_direct_translation_cache (∅ : TlbState)
    (scalar_actual_reset_board_state ram_size).
Proof.
  apply (scalar_direct_cache_lookup_frame (∅ : TlbState)
    ActualResetRHart.actual_reset_final (scalar_actual_reset_board_state ram_size)).
  - apply scalar_actual_reset_board_state_frame.
    intros r' Hr'. simpl in Hr'. unfold sail_tlb_reg.
    destruct Hr' as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]];
      subst r'; discriminate.
  - exact (proj2 scalar_actual_reset_establishes_direct_cache).
Qed.

Local Lemma scalar_actual_reset_board_devices ram_size ram disk sectors :
  R_sail_board_devices
    (init_sys_state (sail_rva20s64_board_config ram_size)
      ActualResetRHart.reset_pc [] ram disk sectors)
    (scalar_actual_reset_board_state ram_size).
Proof.
  constructor.
  - constructor; unfold scalar_actual_reset_board_state; cbn [init_sys_state];
    repeat rewrite register_lookup_set_other
      by (apply register_beq_false_of_neq; vm_compute; discriminate);
      rewrite ST.register_lookup_set; reflexivity.
  - unfold R_sail_sig, scalar_actual_reset_board_state. cbn [init_sys_state].
    repeat split; repeat rewrite register_lookup_set_other
      by (apply register_beq_false_of_neq; vm_compute; discriminate);
      rewrite ST.register_lookup_set; reflexivity.
Qed.

Local Lemma scalar_actual_reset_board_controls ram_size :
  scalar_board_sv39_controls (scalar_actual_reset_board_state ram_size).
Proof.
  constructor.
  - unfold scalar_actual_reset_board_state. apply ST.register_lookup_set.
  - unfold scalar_actual_reset_board_state.
    rewrite register_lookup_set_other by (apply register_beq_false_of_neq; vm_compute; discriminate).
    apply ST.register_lookup_set.
  - rewrite (scalar_actual_reset_board_state_frame ram_size (ST.R_bitvector_64 ST.senvcfg) ltac:(intros r' Hr'; simpl in Hr';
      destruct Hr' as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]];
      subst r'; unfold SailIrqUpdate.r_mip, SailIrqUpdate.r_msip,
        SailIrqUpdate.r_mtimecmp, SailIrqUpdate.r_mtime; intro Heq; discriminate Heq)).
    pose proof (R_hart_senvcfg
      (init_hart_state ActualResetRHart.reset_pc ActualResetRHart.reset_dtb 0)
      ActualResetRHart.actual_reset_final
      ActualResetRHart.actual_reset_establishes_full_R_hart) as Henv.
    cbn [init_hart_state hart_csr init_csr_state csr_senvcfg] in Henv.
    rewrite Henv. reflexivity.
  - rewrite (scalar_actual_reset_board_state_frame ram_size (ST.R_bitvector_64 ST.menvcfg) ltac:(intros r' Hr'; simpl in Hr';
      destruct Hr' as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]];
      subst r'; unfold SailIrqUpdate.r_mip, SailIrqUpdate.r_msip,
        SailIrqUpdate.r_mtimecmp, SailIrqUpdate.r_mtime; intro Heq; discriminate Heq)).
    pose proof (R_hart_menvcfg
      (init_hart_state ActualResetRHart.reset_pc ActualResetRHart.reset_dtb 0)
      ActualResetRHart.actual_reset_final
      ActualResetRHart.actual_reset_establishes_full_R_hart) as Henv.
    cbn [init_hart_state hart_csr init_csr_state csr_menvcfg] in Henv.
    rewrite Henv. reflexivity.
  - rewrite (scalar_actual_reset_board_state_frame ram_size (ST.R_bitvector_64 ST.menvcfg) ltac:(intros r' Hr'; simpl in Hr';
      destruct Hr' as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]];
      subst r'; unfold SailIrqUpdate.r_mip, SailIrqUpdate.r_msip,
        SailIrqUpdate.r_mtimecmp, SailIrqUpdate.r_mtime; intro Heq; discriminate Heq)).
    pose proof (R_hart_menvcfg
      (init_hart_state ActualResetRHart.reset_pc ActualResetRHart.reset_dtb 0)
      ActualResetRHart.actual_reset_final
      ActualResetRHart.actual_reset_establishes_full_R_hart) as Henv.
    cbn [init_hart_state hart_csr init_csr_state csr_menvcfg] in Henv.
    rewrite Henv. reflexivity.
Qed.

Local Lemma scalar_actual_reset_board_software_mip ram_size :
  scalar_mip_software_frame
    (hart_csr (init_hart_state ActualResetRHart.reset_pc ActualResetRHart.reset_dtb 0))
    (scalar_actual_reset_board_state ram_size).
Proof.
  assert (Hraw : sail_mip_raw (scalar_actual_reset_board_state ram_size) = Z_to_bv 64 0).
  { unfold sail_mip_raw, scalar_actual_reset_board_state.
    repeat rewrite register_lookup_set_other
      by (apply register_beq_false_of_neq; vm_compute; discriminate).
    rewrite ST.register_lookup_set; reflexivity. }
  constructor; rewrite Hraw.
  - reflexivity.
  - reflexivity.
  - intros _. reflexivity.
  - reflexivity.
  - unfold six_irq_mask. intros k _ _ _ _ _ _.
    change (Z.testbit 0 (Z.of_N k) = false). apply Z.bits_0.
Qed.

(** PMA is installed by the explicit post-reset register write in
    [scalar_actual_reset_board_state]; this theorem does not assign that write
    to Sail.reset itself. *)
Theorem scalar_actual_reset_establishes_board_boundary ram_size ram disk sectors :
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary
    (init_sys_state (sail_rva20s64_board_config ram_size)
      ActualResetRHart.reset_pc [] ram disk sectors)
    (init_hart_state ActualResetRHart.reset_pc ActualResetRHart.reset_dtb 0)
    (scalar_actual_reset_board_state ram_size).
Proof.
  intro Hsize. constructor.
  - intros hid Hhid. unfold scalar_source_single_hart, init_sys_state.
    cbn [sail_rva20s64_board_config vb_num_harts init_harts_map mkSysState sys_harts].
    rewrite lookup_insert_ne by congruence. reflexivity.
  - unfold init_sys_state. cbn [sail_rva20s64_board_config vb_num_harts init_harts_map mkSysState sys_harts].
    rewrite lookup_insert_eq. reflexivity.
  - reflexivity.
  - apply scalar_actual_reset_board_R_hart.
  - apply scalar_actual_reset_board_devices.
  - change (R_scalar_direct_translation_cache (∅ : TlbState)
      (scalar_actual_reset_board_state ram_size)).
    apply scalar_actual_reset_board_cache.
  - apply scalar_actual_reset_board_controls.
  - apply scalar_actual_reset_board_software_mip.
Qed.
