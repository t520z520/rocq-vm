(** * Writing SIG interrupt inputs preserves architectural hart state *)
From Stdlib Require Import ZArith Lia.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import SailInterruptGenerator.
From RocqVM.ISA Require Import Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  HartStateEquiv XRegBridge PCBridge SailIrqUpdate MachineRegisterEquiv ClockBridge
  ScalarAccessBoardExactPmaSigPlatformStoreGenerated SailBoardInputs ClintEquiv_Profile
  FenceEquiv ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude.

Open Scope Z_scope.

Lemma R_hart_frame_sig h s s' :
  R_hart h s ->
  (forall q, q <> ST.R_bitvector_1 ST.sig_ssip -> q <> ST.R_bitvector_1 ST.sig_msip ->
    q <> ST.R_bitvector_1 ST.sig_seip -> q <> ST.R_bitvector_1 ST.sig_meip -> ST.register_lookup q s' = ST.register_lookup q s) ->
  R_hart h s'.
Proof.
  intros Hh Hframe.
  destruct Hh as [Hpc Hx Hpriv Hmc Hsc Hme Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  constructor.
  - unfold R_pc in *. unfold sail_pc in *.
    rewrite Hpc. symmetry.
    exact (Hframe sail_pc_reg ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)).
  - unfold R_xregs in *. intro r. rewrite Hx. unfold sail_xread.
    destruct (sail_xreg r) as [x|] eqn:Hxr; [|reflexivity].
    symmetry.
    refine (Hframe (ST.R_bitvector_64 x) _ _ _ _); discriminate.
  - unfold R_privilege in *. rewrite Hframe by discriminate. exact Hpriv.
  - destruct Hmc as [Hmisa Hms Hmie Hmideleg Hmedeleg Hmtvec Hmepc Hmcause Hmtval].
    constructor; try (rewrite Hframe by discriminate); assumption.
  - destruct Hsc as [Hstvec Hsscratch Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg Hstimecmp].
    constructor; try (rewrite Hframe by discriminate); assumption.
  - destruct Hme as [Hmscratch Hmcounteren Hmcountinhibit Hmenvcfg].
    constructor; try (rewrite Hframe by discriminate); assumption.
  - destruct Hcnt as [Hcy Hir]. constructor;
      rewrite Hframe by discriminate; assumption.
  - unfold R_counter_inhibit in *. rewrite Hframe by discriminate. exact Hci.
  - intro r. unfold R_fregs in *. unfold sail_fread in *.
    rewrite Hfr. symmetry.
    refine (Hframe (ST.R_bitvector_64 (sail_freg r)) _ _ _ _); discriminate.
  - unfold R_fcsr in *. rewrite Hframe by discriminate. exact Hfcsr.
  - destruct Hpmp as [Hcfg Haddr]. constructor; intro i.
    + unfold sail_pmpcfg_at in *. rewrite Hframe by discriminate. exact (Hcfg i).
    + unfold sail_pmpaddr_at in *. rewrite Hframe by discriminate. exact (Haddr i).
  - unfold R_wait in *. unfold sail_hart_state.
    rewrite Hframe by discriminate. exact Hwait.
  - destruct Hb as [Hsb Htrig Hev Help]. constructor.
    + exact Hsb.
    + rewrite Hframe by discriminate. exact Htrig.
    + rewrite Hframe by discriminate. exact Hev.
    + rewrite Hframe by discriminate. exact Help.
Qed.

Lemma scalar_sig_platform_set_interrupts_preserves_hart level h s :
  R_hart h s -> R_hart h (scalar_sig_platform_set_interrupts level s).
Proof.
  intro Hhart. apply (R_hart_frame_sig h s); [exact Hhart|].
  exact (scalar_sig_platform_set_interrupts_frame level s).
Qed.

Lemma scalar_sig_platform_set_interrupts_preserves_cache level tlb s :
  R_scalar_direct_translation_cache tlb s ->
  R_scalar_direct_translation_cache tlb (scalar_sig_platform_set_interrupts level s).
Proof.
  apply (scalar_direct_cache_lookup_frame tlb s).
  apply scalar_sig_platform_set_interrupts_frame; discriminate.
Qed.

Lemma scalar_sig_platform_set_interrupts_reflects_board level sys s :
  let sys' := BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
    (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys)
    (mkSailSigState level level level level) in
  R_sail_board_devices sys s ->
  R_sail_board_devices sys' (scalar_sig_platform_set_interrupts level s).
Proof.
  intros sys' [Hclint _]. constructor.
  - change (R_clint_hart_zero (sys_clint sys) (scalar_sig_platform_set_interrupts level s)).
    destruct Hclint as [Hmsip Hcmp Htime]. constructor;
      rewrite scalar_sig_platform_set_interrupts_frame by discriminate; assumption.
  - exact (scalar_sig_platform_set_interrupts_reflect level s).
Qed.
