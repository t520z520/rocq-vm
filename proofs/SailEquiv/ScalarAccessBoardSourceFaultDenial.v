(** * Pairing actual Sail PTE denials with source fault-walk obligations *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.Bus Require Import SailInterruptGenerator.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv PmpEquiv Sv39EquivPmpScan
  ScalarAccessBoardPteDenied
  ScalarAccessSourceFaultWalk ScalarAccessSourceWalk ScalarAccessSourceRamTrace
  ScalarAccessBoardRamPma ScalarAccessBootPma Sv39EquivPtePma Sv39EquivWalkBody.

Open Scope Z_scope.

(** In the concrete source-board PMA map, only MainMemory has the PTE-read
    permission. Thus a permitted W8 PTE read is necessarily inside the same
    RAM aperture used by the source bus relation. *)
Lemma scalar_sail_board_pte_allow_implies_ram_range ram_size hid (pa : paddr) :
  0 < ram_size <= 0x80000000 ->
  pma_check_access
    (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    pa W8 AccLoad false true <> None ->
  range_contains 0x80000000 ram_size pa W8 = true.
Proof.
  intros Hsize Hallow.
  assert (Hvalid : paddr_valid pa = true).
  { unfold pma_check_access in Hallow.
    change (pma_check_range
      (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
      pa 8 AccLoad false true <> None) in Hallow.
    unfold pma_check_range in Hallow.
    destruct (paddr_valid pa) eqn:Hv; [reflexivity|].
    cbn in Hallow. contradiction. }
  assert (Hlookup : exists attrs,
      lookup_pma (cfg_regions
        (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)) pa 8 = Some attrs).
  { unfold pma_check_access in Hallow.
    change (pma_check_range
      (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
      pa 8 AccLoad false true <> None) in Hallow.
    unfold pma_check_range in Hallow. rewrite Hvalid in Hallow.
    destruct (lookup_pma (cfg_regions
      (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)) pa 8)
      as [attrs|] eqn:Hattrs; [eauto|contradiction]. }
  destruct Hlookup as [attrs Hattrs].
  assert (Hperm : pma_pte_read attrs && pma_readable attrs = true).
  { unfold pma_check_access in Hallow.
    change (pma_check_range
      (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
      pa 8 AccLoad false true <> None) in Hallow.
    unfold pma_check_range in Hallow. rewrite Hvalid, Hattrs in Hallow.
    destruct (pma_pte_read attrs && pma_readable attrs) eqn:Hperm;
      [reflexivity|cbn in Hallow; contradiction]. }
  unfold board_to_platform_cfg, sail_rva20s64_board_config in Hattrs.
  cbn [cfg_regions vb_sail_profile vb_rom_base vb_rom_size vb_clint_base
    vb_clint_size vb_plic_base vb_plic_size vb_uart_base vb_uart_size
    vb_blk_base vb_blk_size vb_ram_base vb_ram_size] in Hattrs.
  cbn [app lookup_pma] in Hattrs.
  destruct (pma_region_contains
    (mkPMARegion (Z_to_bv 64 sail_sig_base) sail_sig_size pma_mmio_attrs) pa 8)
    eqn:Hsig; cbn [lookup_pma] in Hattrs.
  - inversion Hattrs; subst. cbn [pma_pte_read pma_readable pma_mmio_attrs] in Hperm.
    discriminate.
  - destruct (pma_region_contains
      (mkPMARegion (Z_to_bv 64 0x1000) 0x1000 pma_rom_attrs) pa 8)
      eqn:Hrom; cbn [lookup_pma] in Hattrs.
    + inversion Hattrs; subst. cbn [pma_pte_read pma_readable pma_rom_attrs] in Hperm.
      discriminate.
    + destruct (pma_region_contains
        (mkPMARegion (Z_to_bv 64 0x02000000) 0xC0000 pma_mmio_attrs) pa 8)
        eqn:Hclint; cbn [lookup_pma] in Hattrs.
      * inversion Hattrs; subst. cbn [pma_pte_read pma_readable pma_mmio_attrs] in Hperm.
        discriminate.
      * destruct (pma_region_contains
          (mkPMARegion (Z_to_bv 64 0) 0 pma_mmio_attrs) pa 8)
          eqn:Hplic; cbn [lookup_pma] in Hattrs.
        -- inversion Hattrs; subst. cbn [pma_pte_read pma_readable pma_mmio_attrs] in Hperm.
           discriminate.
        -- destruct (pma_region_contains
            (mkPMARegion (Z_to_bv 64 0) 0 pma_mmio_attrs) pa 8)
            eqn:Huart; cbn [lookup_pma] in Hattrs.
           ++ inversion Hattrs; subst. cbn [pma_pte_read pma_readable pma_mmio_attrs] in Hperm.
              discriminate.
           ++ destruct (pma_region_contains
               (mkPMARegion (Z_to_bv 64 0) 0 pma_mmio_attrs) pa 8)
               eqn:Hblk; cbn [lookup_pma] in Hattrs.
              ** inversion Hattrs; subst. cbn [pma_pte_read pma_readable pma_mmio_attrs] in Hperm.
                 discriminate.
              ** destruct (pma_region_contains
                   (mkPMARegion (Z_to_bv 64 0x80000000) ram_size pma_ram_attrs) pa 8)
                   eqn:Hram; cbn [lookup_pma] in Hattrs.
                 --- inversion Hattrs; subst.
                     unfold pma_region_contains in Hram.
                     apply bool_decide_eq_true_1 in Hram.
                     cbn [pma_base pma_size] in Hram.
                     rewrite Z_to_bv_unsigned in Hram.
                     rewrite bv_wrap_small in Hram
                       by (change (bv_modulus 64) with (2^64); lia).
                     change (0x80000000 <= bv_unsigned pa /\
                       bv_unsigned pa + 8 <= 0x80000000 + ram_size) in Hram.
                     unfold range_contains. apply bool_decide_eq_true. exact Hram.
                 --- discriminate.
Qed.

Lemma scalar_sail_board_pte_busfault_impossible ram_size hid base (pa : paddr) ram :
  0 < ram_size <= 0x80000000 ->
  base = 0x80000000 ->
  pma_check_access
    (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    pa W8 AccLoad false true <> None ->
  ram_bus_step base ram_size (BusLoad pa W8 RPTW) ram BusFault ram -> False.
Proof.
  intros Hsize Hbase Hpma Hbus. subst base.
  pose proof (scalar_sail_board_pte_allow_implies_ram_range ram_size hid pa
    Hsize Hpma) as Hrange.
  inversion Hbus; subst; try discriminate.
  match goal with
  | Hout : range_contains 0x80000000 ram_size pa W8 = false |- _ =>
      rewrite Hrange in Hout; discriminate
  end.
Qed.

(** When the source Sv39 configuration is the actual board PMA and its PTE
    trace is executed by the matching RAM bus, the PTW BusFault constructor is
    unreachable. Consequently every produced PTW transaction is a BusOk
    ordinary load, which supplies the success premise of the checked fault
    walk. *)
Theorem scalar_sail_board_ptw_trace_success ram_size hid cs eff acc va level (table : mword 44)
    txns leaf err base ram :
  0 < ram_size <= 0x80000000 ->
  base = 0x80000000 ->
  sv39_ptw (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    cs eff acc va level (bv_unsigned table) txns leaf err ->
  bus_txns_step (ram_bus_step base ram_size) txns ram ram ->
  Forall scalar_ram_load_store_success txns.
Proof.
  intros Hsize Hbase Hwalk.
  induction Hwalk; intro Hbus.
  - constructor.
  - exfalso.
    inversion Hbus as [s0 | req resp rest s0 s1 s2 Hstep Htail]; subst.
    inversion Htail; subst.
    eapply scalar_sail_board_pte_busfault_impossible; eauto.
  - constructor; [split; [exact I|eexists; reflexivity]|constructor].
  - constructor; [split; [exact I|eexists; reflexivity]|constructor].
  - constructor; [split; [exact I|eexists; reflexivity]|constructor].
  - constructor; [split; [exact I|eexists; reflexivity]|constructor].
  - destruct (ScalarAccessSourceWalk.scalar_ram_ptw_head_and_tail _ _ _ _ _ _ Hbus)
      as [_ Htail].
    constructor; [split; [exact I|eexists; reflexivity]|].
    eapply IHHwalk. exact Htail.
  - constructor; [split; [exact I|eexists; reflexivity]|constructor].
Qed.

(** PTE-read PMA denial in the source configuration must also be a denial in
    the JSON PMA configuration used by Sail. This is the only aperture
    compatibility condition needed when [cfg] is the board's source PMA map;
    the PMP-denied case is independent of PMA and needs no such condition. *)
Definition scalar_pte_pma_denial_reflects_to_sail (cfg : PlatformConfig) : Prop :=
  forall pa,
    pma_check_access cfg pa W8 AccLoad false true = None ->
    pma_check_access sail_rva20s64_platform pa W8 AccLoad false true = None.

(** Exact concrete-board Sail denial traces discharge the generic source
    denial premise used by the recursive Sv39 fault-walk proof. The HTIF
    hypothesis is retained here to match the successful-prefix PTE-read
    profile, although a denied read itself returns before any HTIF access. *)
Theorem scalar_sail_board_pte_denials_pair_source cfg ram_size cs base va s ram :
  0 < ram_size <= 0x80000000 ->
  base = 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  scalar_pte_pma_denial_reflects_to_sail cfg ->
  scalar_pte_denials_paired cfg cs base ram_size va s ram.
Proof.
  intros Hsize Hbase Hpmp Hlegal Hregions Hhtif Hreflect.
  unfold scalar_pte_denials_paired.
  intros level table Hdenied.
  set (pa := sv39_walk_pte_address va level table) in *.
  destruct Hdenied as [Hpmp_denied | Hpma_denied].
  - destruct (scalar_sail_board_pte_pmp_denied ram_size cs base va s ram level table
      Hsize Hbase Hpmp Hlegal Hregions Hpmp_denied) as [tr [Hrun Hempty]].
    exists (ST.Physaddr pa, ST.E_Load_Access_Fault tt), tr. auto.
  - destruct (scalar_sail_board_pte_pma_denied ram_size cs base va s ram level table
      Hsize Hbase Hpmp Hlegal Hregions (Hreflect pa Hpma_denied))
      as [tr [Hrun Hempty]].
    exists (ST.Physaddr pa, ST.E_Load_Access_Fault tt), tr. auto.
Qed.

(** For the fixed source JSON PMA map, denial reflection is identity. *)
Corollary scalar_sail_json_pte_denials_pair_source ram_size cs base va s ram :
  0 < ram_size <= 0x80000000 ->
  base = 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  scalar_pte_denials_paired sail_rva20s64_platform cs base ram_size va s ram.
Proof.
  intros Hsize Hbase Hpmp Hlegal Hregions Hhtif.
  eapply scalar_sail_board_pte_denials_pair_source; eauto.
  intros pa Hnone. exact Hnone.
Qed.

(** Board-PMA specialization with the explicit cross-profile condition exposed
    at the call site for source fault-walk composition. *)
Corollary scalar_sail_board_cfg_pte_denials_pair_source ram_size hid cs base va s ram :
  0 < ram_size <= 0x80000000 ->
  base = 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  scalar_pte_pma_denial_reflects_to_sail
    (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid) ->
  scalar_pte_denials_paired
    (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    cs base ram_size va s ram.
Proof.
  intros Hsize Hbase Hpmp Hlegal Hregions Hhtif Hreflect.
  eapply scalar_sail_board_pte_denials_pair_source; eauto.
Qed.
