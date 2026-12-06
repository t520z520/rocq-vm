(** * Derive the generated W8 mtime PMA check from the configured JSON table *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import CSR PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ScalarAccessSailPma
  SailScalarPhysicalBus SailPhysicalBus ScalarAccessBootPma ScalarAccessBoardClintCheckedRead
  ClintEquiv_Profile.

Import ListNotations.
Open Scope Z_scope.

Local Definition board_mtime_pa : paddr := Z_to_bv 64 0x0200BFF8.

Local Lemma scalar_mtime_json_pma_check :
  pma_check_range sail_rva20s64_platform board_mtime_pa 8 AccLoad false false =
    Some pma_mmio_attrs.
Proof.
  unfold pma_check_range, sail_rva20s64_platform, mkPlatformConfig, board_mtime_pa.
  cbn [cfg_regions lookup_pma pma_region_contains pma_base pma_size pma_attrs].
  cbv [pma_region_contains pma_base pma_size pma_attrs pma_mmio_attrs
    Z_to_bv bv_unsigned bv_wrap bv_modulus width_bytes_Z width_bytes].
  vm_compute. reflexivity.
Qed.

Local Lemma scalar_mtime_pma_register_run `{FloatOps} bcfg s mem info :
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  info = ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0 ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmaCheck (ST.Physaddr board_mtime_pa) 8 (ST.Load ST.Data) ST.PBMT_PMA false)
    (s, mem) (Values.Ok info) (s, mem) tr.
Proof.
  intros Htable Hinfo.
  pose proof scalar_configured_pma_regions_agree as [Hregions _].
  assert (Hnonwrap : bv_unsigned board_mtime_pa + 8 < 2 ^ 64).
  { unfold board_mtime_pa. vm_compute. reflexivity. }
  assert (Hvalid : paddr_valid board_mtime_pa = true).
  { unfold paddr_valid, board_mtime_pa. vm_compute. reflexivity. }
  assert (Hregions_s : Forall2 R_scalar_pma_region
      (cfg_regions sail_rva20s64_platform)
      (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)).
  { rewrite Htable. exact Hregions. }
  destruct (sail_scalar_pma_check_matches_source sail_rva20s64_platform s false
    board_mtime_pa 8 Hregions_s ltac:(lia) Hnonwrap Hvalid)
    as [trace Hrun].
  rewrite scalar_mtime_json_pma_check in Hrun.
  assert (Haligned : Sail.is_aligned_paddr (ST.Physaddr board_mtime_pa) 8 = true).
  { unfold Sail.is_aligned_paddr, board_mtime_pa. vm_compute. reflexivity. }
  rewrite Hinfo. rewrite Haligned in Hrun.
  exists trace. eapply (sail_run_embed (with_registers reject_effects)
    (sail_scalar_physical_effects bcfg) (fun sr => (sr, mem))) in Hrun.
  - exact Hrun.
  - intros T op sr ans sr' Hop. destruct op;
      cbn [with_registers reject_effects sail_scalar_physical_effects sail_physical_effects
        with_registers_and_bus] in Hop; try discriminate;
      inversion Hop; subst; reflexivity.
Qed.

(** Only the actual PMP decision and generated MMIO aperture check remain as
    policy premises; the generated PMA table decision is now derived from the
    concrete Sail boot configuration. *)
Theorem scalar_sail_board_bare_mtime_checked_read_from_table `{FloatOps}
    bcfg st s mem priv tpmp tmmio :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmpCheck (ST.Physaddr board_mtime_pa) 8 (ST.Load ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.within_mmio_readable (ST.Physaddr board_mtime_pa) 8)
    (s, mem) true (s, mem) tmmio ->
  exists trace, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.checked_mem_read (ST.Load ST.Data) ST.PBMT_PMA priv
      (ST.Physaddr board_mtime_pa) 8 false false false false)
    (s, mem) (Values.Ok (clint_mtime st, tt)) (s, mem) trace.
Proof.
  intros Hhart Hclint Htable Hpmp Hmmio.
  set (info := ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0).
  destruct (@scalar_mtime_pma_register_run H bcfg s mem info Htable eq_refl)
    as [tpma Hpmarun].
  assert (Hcheck : sail_run (sail_scalar_physical_effects bcfg)
      (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv
        (ST.Physaddr board_mtime_pa) 8 false)
      (s, mem) (Values.Ok info) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpmarun |].
    cbn beta iota zeta. constructor. }
  eapply sail_board_clint_mtime_checked_read with (info := info)
    (tpma := tpma ++ []) (tpmp := tpmp) (tmmio := tmmio).
  - exact Hhart.
  - exact Hclint.
  - exact Hcheck.
  - exact Hpmp.
  - exact Hmmio.
Qed.

(** Generated translation-and-read body with PMA supplied by the actual JSON
    table. PMP still reflects the source policy premise; address translation
    and the readable MMIO aperture are the caller's concrete runs. *)
Theorem scalar_sail_board_bare_mtime_translate_and_read_value `{FloatOps}
    bcfg st s mem priv ttranslate tpmp tmmio :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translateAddr (ST.Virtaddr board_mtime_pa) (ST.Load ST.Data) priv)
    (s, mem)
    (Values.Ok (ST.Physaddr board_mtime_pa, ST.PBMT_PMA, tt))
    (s, mem) ttranslate ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmpCheck (ST.Physaddr board_mtime_pa) 8 (ST.Load ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.within_mmio_readable (ST.Physaddr board_mtime_pa) 8)
    (s, mem) true (s, mem) tmmio ->
  exists trace, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translate_and_read_value (ST.Virtaddr board_mtime_pa) 8
      (ST.Load ST.Data)
      {| ST.AccessInfo_eff_privilege := priv;
         ST.AccessInfo_pmlen := 0;
         ST.AccessInfo_as_guest := false |} false false false)
    (s, mem) (Values.Ok (ST.Physaddr board_mtime_pa, clint_mtime st))
    (s, mem) (ttranslate ++ trace)%list.
Proof.
  intros Hhart Hclint Htable Htranslate Hpmp Hmmio.
  set (info := ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0).
  destruct (@scalar_mtime_pma_register_run H bcfg s mem info Htable eq_refl)
    as [tpma Hpmarun].
  assert (Hcheck : sail_run (sail_scalar_physical_effects bcfg)
      (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv
        (ST.Physaddr board_mtime_pa) 8 false)
      (s, mem) (Values.Ok info) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpmarun |].
    cbn beta iota zeta. constructor. }
  eapply sail_board_clint_mtime_translate_and_read_value with
    (st := st) (s := s) (mem := mem) (priv := priv)
    (ttranslate := ttranslate) (info := info) (tpma := tpma ++ [])
    (tpmp := tpmp) (tmmio := tmmio).
  - exact Hhart.
  - exact Hclint.
  - exact Htranslate.
  - exact Hcheck.
  - exact Hpmp.
  - exact Hmmio.
Qed.
