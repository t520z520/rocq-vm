(** * A generated Sail PMA table with the scalar board's exact address ranges *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import SailInterruptGenerator.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  ScalarAccessSailPma ScalarFetchPma Sv39EquivPtePma FenceEquiv
  HartStateEquiv XRegBridge PCBridge ClockBridge PmpEquiv MachineRegisterEquiv
  ScalarAccessBoardInitialBare ScalarAccessBoardBoundary.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_exact_sail_pma (attrs : PMAAttributes) : ST.PMA :=
  let ram := match pma_mem_type attrs with MainMemory => true | IOMemory => false end in
  {| ST.PMA_mem_type := if ram then ST.MainMemory else ST.IOMemory;
     ST.PMA_cacheable := ram || negb (pma_writable attrs);
     ST.PMA_coherent := ram || pma_writable attrs;
     ST.PMA_executable := pma_executable attrs;
     ST.PMA_readable := pma_readable attrs;
     ST.PMA_writable := pma_writable attrs;
     ST.PMA_read_idempotent := ram || negb (pma_writable attrs);
     ST.PMA_write_idempotent := ram || negb (pma_writable attrs);
     ST.PMA_misaligned_exceptions :=
       {| ST.PMAMisalignedExceptions_load_store := None;
          ST.PMAMisalignedExceptions_vector := None;
          ST.PMAMisalignedExceptions_amo := ST.AccessFault;
          ST.PMAMisalignedExceptions_lrsc := ST.AccessFault |};
     ST.PMA_atomic_support := if pma_amo_supported attrs then ST.AMOCASQ else ST.AMONone;
     ST.PMA_reservability := if pma_lrsc_supported attrs then ST.RsrvEventual else ST.RsrvNone;
     ST.PMA_supports_cbo_zero := ram;
     ST.PMA_supports_pte_read := pma_pte_read attrs && pma_readable attrs;
     ST.PMA_supports_pte_write := pma_pte_write attrs && pma_writable attrs;
     ST.PMA_misaligned_atomicity_granule_size_exp := 0;
     ST.PMA_vector_misaligned_atomicity_granule_size_exp := 0 |}.

Definition scalar_exact_sail_pma_region (region : PMARegion) : ST.PMA_Region :=
  {| ST.PMA_Region_base := pma_base region;
     ST.PMA_Region_size := Z_to_bv 64 (pma_size region);
     ST.PMA_Region_attributes := scalar_exact_sail_pma (pma_attrs region);
     ST.PMA_Region_include_in_device_tree :=
       match pma_mem_type (pma_attrs region) with MainMemory => true | IOMemory => false end |}.

Definition scalar_exact_board_pma_regions ram_size : list ST.PMA_Region :=
  map scalar_exact_sail_pma_region
    (cfg_regions (board_to_platform_cfg (sail_rva20s64_board_config ram_size) 0)).

Lemma scalar_exact_pma_region_agrees region :
  0 <= pma_size region ->
  bv_unsigned (pma_base region) + pma_size region < 2 ^ 64 ->
  R_scalar_pma_region region (scalar_exact_sail_pma_region region) /\
  R_scalar_fetch_pma_region region (scalar_exact_sail_pma_region region) /\
  R_pte_pma_region region (scalar_exact_sail_pma_region region).
Proof.
  intros Hsize Hwrap.
  assert (Hbound : 0 <= pma_size region < 2 ^ 64).
  { pose proof (bv_unsigned_in_range 64 (pma_base region)). cbn in *. lia. }
  assert (Hvalue : bv_unsigned (Z_to_bv 64 (pma_size region)) = pma_size region).
  { rewrite Z_to_bv_unsigned, bv_wrap_small by exact Hbound. reflexivity. }
  split; [|split].
  - constructor; [reflexivity|exact Hvalue|exact Hwrap|constructor; reflexivity].
  - constructor; [reflexivity|exact Hvalue|exact Hwrap|reflexivity].
  - constructor; [reflexivity|exact Hvalue|exact Hwrap|reflexivity].
Qed.

Lemma scalar_exact_pma_table_agrees regions :
  Forall (fun region => 0 <= pma_size region /\
    bv_unsigned (pma_base region) + pma_size region < 2 ^ 64) regions ->
  Forall2 R_scalar_pma_region regions (map scalar_exact_sail_pma_region regions) /\
  Forall2 R_scalar_fetch_pma_region regions (map scalar_exact_sail_pma_region regions) /\
  Forall2 R_pte_pma_region regions (map scalar_exact_sail_pma_region regions).
Proof.
  induction 1 as [|region regions [Hsize Hwrap] Htail [Hscalar [Hfetch Hpte]]].
  - repeat constructor.
  - destruct (scalar_exact_pma_region_agrees region Hsize Hwrap) as [Hs [Hf Hp]].
    split; [|split]; constructor; assumption.
Qed.

Theorem scalar_exact_board_pma_tables_agree ram_size :
  0 < ram_size <= 0x80000000 ->
  let regions := cfg_regions (board_to_platform_cfg (sail_rva20s64_board_config ram_size) 0) in
  let sail_regions := scalar_exact_board_pma_regions ram_size in
  Forall2 R_scalar_pma_region regions sail_regions /\
  Forall2 R_scalar_fetch_pma_region regions sail_regions /\
  Forall2 R_pte_pma_region regions sail_regions.
Proof.
  intro Hsize. cbn beta zeta. unfold scalar_exact_board_pma_regions.
  apply scalar_exact_pma_table_agrees.
  change (Forall (fun region => 0 <= pma_size region /\
    bv_unsigned (pma_base region) + pma_size region < 2 ^ 64)
    [mkPMARegion (Z_to_bv 64 sail_sig_base) sail_sig_size pma_mmio_attrs;
     mkPMARegion (Z_to_bv 64 0x1000) 0x1000 pma_rom_attrs;
     mkPMARegion (Z_to_bv 64 0x02000000) 0xC0000 pma_mmio_attrs;
     mkPMARegion (Z_to_bv 64 0) 0 pma_mmio_attrs;
     mkPMARegion (Z_to_bv 64 0) 0 pma_mmio_attrs;
     mkPMARegion (Z_to_bv 64 0) 0 pma_mmio_attrs;
     mkPMARegion (Z_to_bv 64 0x80000000) ram_size pma_ram_attrs]).
  do 6 (apply Forall_cons; [split; vm_compute; first [reflexivity | discriminate] |]).
  apply Forall_cons.
  - change (0 <= ram_size /\ 2147483648 + ram_size < 18446744073709551616).
    lia.
  - apply Forall_nil.
Qed.

Theorem scalar_exact_board_data_pma_agrees ram_size s (store : bool) (pa : paddr) width :
  0 < ram_size <= 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  0 < width <= 8 ->
  bv_unsigned pa + width < 2 ^ 64 ->
  paddr_valid pa = true ->
  let cfg := board_to_platform_cfg (sail_rva20s64_board_config ram_size) 0 in
  let addr := ST.Physaddr pa in
  let access := if store then ST.Store ST.Data else ST.Load ST.Data in
  let acc := if store then AccStore else AccLoad in
  let fault := if store then ST.E_SAMO_Access_Fault tt else ST.E_Load_Access_Fault tt in
  let split := if Sail.is_aligned_paddr addr width then ST.CannotSplit else ST.CanSplit in
  exists trace,
    sail_run (with_registers reject_effects)
      (Sail.pmaCheck addr width access ST.PBMT_PMA false) s
      (match pma_check_range cfg pa width acc false false with
       | Some _ => Values.Ok (ST.Build_Phys_Mem_Access_Info split 0)
       | None => Values.Err fault
       end) s trace.
Proof.
  intros Hsize Hregions Hwidth Hbound Hvalid cfg addr access acc fault split.
  apply sail_scalar_pma_check_matches_source; try assumption.
  rewrite Hregions. exact (proj1 (scalar_exact_board_pma_tables_agree ram_size Hsize)).
Qed.

Corollary scalar_exact_board_pma_rejects_unrouted_uart s :
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr (Z_to_bv 64 0x10000000)) 4 (ST.Load ST.Data) ST.PBMT_PMA false)
    s (Values.Err (ST.E_Load_Access_Fault tt)) s trace.
Proof.
  intro Htable.
  exact (scalar_exact_board_data_pma_agrees 0x80000000 s false (Z_to_bv 64 0x10000000) 4
    ltac:(lia) Htable ltac:(lia) ltac:(vm_compute; reflexivity) eq_refl).
Qed.

Definition scalar_configure_exact_board_pma ram_size s :=
  ST.register_set (ST.R_list_PMA_Region ST.pma_regions) (scalar_exact_board_pma_regions ram_size) s.

Lemma scalar_configure_exact_board_pma_table ram_size s :
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions)
    (scalar_configure_exact_board_pma ram_size s) = scalar_exact_board_pma_regions ram_size.
Proof. unfold scalar_configure_exact_board_pma. apply register_lookup_set_same. Qed.

Lemma scalar_configure_exact_board_pma_other ram_size s reg :
  reg <> ST.R_list_PMA_Region ST.pma_regions ->
  ST.register_lookup reg (scalar_configure_exact_board_pma ram_size s) = ST.register_lookup reg s.
Proof.
  intro Hother. unfold scalar_configure_exact_board_pma.
  apply register_lookup_set_other, register_beq_false_of_neq. exact Hother.
Qed.

Local Lemma scalar_hart_pma_lookup_frame h s s' :
  R_hart h s ->
  (forall q, q <> ST.R_list_PMA_Region ST.pma_regions -> ST.register_lookup q s' = ST.register_lookup q s) ->
  R_hart h s'.
Proof.
  intros Hh Hframe.
  destruct Hh as [Hpc Hx Hpriv Hmc Hsc Hme Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  constructor.
  - unfold R_pc in *. unfold sail_pc in *.
    rewrite Hpc. symmetry.
    exact (Hframe sail_pc_reg ltac:((intro Hbad; discriminate Hbad))).
  - unfold R_xregs in *. intro r. rewrite Hx. unfold sail_xread.
    destruct (sail_xreg r) as [x|] eqn:Hxr; [|reflexivity].
    symmetry.
    exact (Hframe (ST.R_bitvector_64 x) ltac:((intro Hbad; discriminate Hbad))).
  - unfold R_privilege in *. rewrite Hframe by (intro Hbad; discriminate Hbad). exact Hpriv.
  - destruct Hmc as [Hmisa Hms Hmie Hmideleg Hmedeleg Hmtvec Hmepc Hmcause Hmtval].
    constructor; try (rewrite Hframe by (intro Hbad; discriminate Hbad)); assumption.
  - destruct Hsc as [Hstvec Hsscratch Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg Hstimecmp].
    constructor; try (rewrite Hframe by (intro Hbad; discriminate Hbad)); assumption.
  - destruct Hme as [Hmscratch Hmcounteren Hmcountinhibit Hmenvcfg].
    constructor; try (rewrite Hframe by (intro Hbad; discriminate Hbad)); assumption.
  - destruct Hcnt as [Hcy Hir]. constructor;
      rewrite Hframe by (intro Hbad; discriminate Hbad); assumption.
  - unfold R_counter_inhibit in *. rewrite Hframe by (intro Hbad; discriminate Hbad). exact Hci.
  - intro r. unfold R_fregs in *. unfold sail_fread in *.
    rewrite Hfr. symmetry.
    exact (Hframe (ST.R_bitvector_64 (sail_freg r)) ltac:((intro Hbad; discriminate Hbad))).
  - unfold R_fcsr in *. rewrite Hframe by (intro Hbad; discriminate Hbad). exact Hfcsr.
  - destruct Hpmp as [Hcfg Haddr]. constructor; intro i.
    + unfold sail_pmpcfg_at in *. rewrite Hframe by (intro Hbad; discriminate Hbad). exact (Hcfg i).
    + unfold sail_pmpaddr_at in *. rewrite Hframe by (intro Hbad; discriminate Hbad). exact (Haddr i).
  - unfold R_wait in *. unfold sail_hart_state.
    rewrite Hframe by (intro Hbad; discriminate Hbad). exact Hwait.
  - destruct Hb as [Hsb Htrig Hev Help]. constructor.
    + exact Hsb.
    + rewrite Hframe by (intro Hbad; discriminate Hbad). exact Htrig.
    + rewrite Hframe by (intro Hbad; discriminate Hbad). exact Hev.
    + rewrite Hframe by (intro Hbad; discriminate Hbad). exact Help.
Qed.

Theorem scalar_configure_exact_board_pma_preserves_architecture h s ram_size :
  R_hart h s -> R_hart h (scalar_configure_exact_board_pma ram_size s).
Proof.
  intro Hrelated. apply (scalar_hart_pma_lookup_frame h s); [exact Hrelated|].
  intros reg Hother. exact (scalar_configure_exact_board_pma_other ram_size s reg Hother).
Qed.

Theorem scalar_exact_board_pma_reset ram_size :
  4 <= ram_size <= 0x80000000 ->
  let s := scalar_configure_exact_board_pma ram_size (scalar_board_reset_sail_state ram_size) in
  R_hart scalar_board_reset_hart s /\
  R_pte_pma_regions (board_to_platform_cfg (sail_rva20s64_board_config ram_size) 0) s.
Proof.
  intros Hsize s. split.
  - apply scalar_configure_exact_board_pma_preserves_architecture.
    exact (scalar_boundary_hart_related _ _ _
      (proj1 (scalar_board_reset_starts_at_bare_boundary ram_size ∅ ∅ 0 Hsize))).
  - unfold R_pte_pma_regions, s. rewrite scalar_configure_exact_board_pma_table.
    exact (proj2 (proj2 (scalar_exact_board_pma_tables_agree ram_size ltac:(lia)))).
Qed.
