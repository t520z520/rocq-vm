(** * Generated W8 mtimecmp read and its concrete board observation *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailScalarPhysicalBus SailPhysicalBus ScalarAccessTranslatedRamRead
  ScalarAccessBoardClintCheckedRead ScalarAccessClintCompareObservation
  ScalarAccessPmaRangeComposition ScalarAccessBoardClintLoadRoute BoardMmioTrace
  ClintEquiv_Profile ClintEquiv_TimerW8 ScalarAccessSailPma ScalarAccessBootPma
  ScalarAccessSetupPmm ScalarMstatusModePreservation ScalarAccessPmpScan ScalarAccessVirtualRead
  HartStateEquiv PmpEquiv RamChunks SailScalarPhysicalBusEmbed ScalarAccessPaging ScalarAccessPointerMask IrqEquivTimerProfile
  Sv39EquivPmpScan ScalarAccessBareTranslation SailPostlude.

Import ListNotations.
Open Scope Z_scope.


Definition scalar_mtimecmp0_pa : paddr := Z_to_bv 64 0x02004000.

Theorem scalar_sail_board_bare_mtimecmp0_access_setup cfg h s mem rs (imm : mword 12) :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  bv_add (read_xreg h rs) (sext64 imm) = scalar_mtimecmp0_pa ->
  eff = PrivM ->
  R_hart h s ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  exists info_trace address_trace paging_trace,
    sail_run (sail_scalar_physical_effects cfg)
      (Sail.default_access_info (ST.Load ST.Data)) (s, mem)
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
      (s, mem) info_trace /\
    sail_run (sail_scalar_physical_effects cfg)
      (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm)
        (ST.Load ST.Data)
        {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
           ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} 8)
      (s, mem)
      (ST.Ext_DataAddr_OK (ST.Virtaddr scalar_mtimecmp0_pa))
      (s, mem) address_trace /\
    sail_run (sail_scalar_physical_effects cfg)
      (Sail.is_vmem_active (pmp_sail_priv eff)) (s, mem) false (s, mem) paging_trace /\
    is_aligned scalar_mtimecmp0_pa W8 = true /\
    Sail.plat_misaligned_exception (ST.Load ST.Data) false = None /\
    Sail.split_on_page_boundary (Sail.bits_of_virtaddr (ST.Virtaddr scalar_mtimecmp0_pa)) 8 =
      ST.returnM (8, 0) /\
    (false && (0 >? 0))%bool = false.
Proof.
  intros cs eff Hva Hmachine Hrelated Hstatus Hpaging HS Hpmm.
  destruct (sail_scalar_access_setup_from_pmm_profile cfg h s mem false W8 rs imm
    Hrelated Hstatus Hpaging HS Hpmm)
    as (info_trace & address_trace & paging_trace & [Hinfo [Haddr Hpaging_run]]).
  fold cs eff in Hinfo, Haddr, Hpaging_run.
  cbn beta iota in Hinfo, Haddr, Hpaging_run.
  rewrite Hva in Haddr.
  assert (Hinact : translation_active cs eff = false) by (rewrite Hmachine; reflexivity).
  rewrite Hinact in Hpaging_run.
  exists info_trace, address_trace, paging_trace. repeat split; try assumption.
Qed.

Local Lemma scalar_mtimecmp0_pmp_allow_from_source bcfg cs s rom ram priv :
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv scalar_mtimecmp0_pa W8 AccLoad = true ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmpCheck (ST.Physaddr scalar_mtimecmp0_pa) 8 (ST.Load ST.Data)
      (pmp_sail_priv priv))
    (s, mkSailPhysicalMemory rom ram) None (s, mkSailPhysicalMemory rom ram) tr.
Proof.
  intros Hrel Hlegal Hallow.
  destruct (sail_scalar_pmp_scan_from_table_on_board bcfg rom cs s ram scalar_mtimecmp0_pa
    8 priv AccLoad Hrel Hlegal
    ltac:(change (0 <= 8 < 18446744073709551616); lia)) as (tr & Hrun).
  change (sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmpCheck (ST.Physaddr scalar_mtimecmp0_pa) 8 (ST.Load ST.Data) (pmp_sail_priv priv))
    (s, mkSailPhysicalMemory rom ram)
    (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) priv scalar_mtimecmp0_pa W8 AccLoad))
    (s, mkSailPhysicalMemory rom ram) tr) in Hrun.
  rewrite Hallow in Hrun. now exists tr.
Qed.

Local Lemma scalar_mtimecmp0_uint64 (w : mword 64) :
  @Operators_mwords.uint 64 w = @bv_unsigned 64%N w.
Proof.
  unfold Operators_mwords.uint, MachineWord.MachineWord.word_to_N.
  cbn. apply Z2N.id, bv_unsigned_in_range.
Qed.

Local Lemma scalar_mtimecmp0_json_pma_check :
  pma_check_range sail_rva20s64_platform scalar_mtimecmp0_pa 8 AccLoad false false =
    Some pma_mmio_attrs.
Proof.
  unfold pma_check_range, sail_rva20s64_platform, mkPlatformConfig, scalar_mtimecmp0_pa.
  cbn [cfg_regions lookup_pma pma_region_contains pma_base pma_size pma_attrs].
  cbv [pma_region_contains pma_base pma_size pma_attrs pma_mmio_attrs
    Z_to_bv bv_unsigned bv_wrap bv_modulus width_bytes_Z width_bytes].
  vm_compute. reflexivity.
Qed.

Local Lemma scalar_mtimecmp0_pma_register_run `{FloatOps} bcfg s mem info :
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  info = ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0 ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmaCheck (ST.Physaddr scalar_mtimecmp0_pa) 8 (ST.Load ST.Data) ST.PBMT_PMA false)
    (s, mem) (Values.Ok info) (s, mem) tr.
Proof.
  intros Htable Hinfo.
  pose proof scalar_configured_pma_regions_agree as [Hregions _].
  assert (Hnonwrap : bv_unsigned scalar_mtimecmp0_pa + 8 < 2 ^ 64).
  { unfold scalar_mtimecmp0_pa. vm_compute. reflexivity. }
  assert (Hvalid : paddr_valid scalar_mtimecmp0_pa = true).
  { unfold paddr_valid, scalar_mtimecmp0_pa. vm_compute. reflexivity. }
  assert (Hregions_s : Forall2 R_scalar_pma_region
      (cfg_regions sail_rva20s64_platform)
      (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)).
  { rewrite Htable. exact Hregions. }
  destruct (sail_scalar_pma_check_matches_source sail_rva20s64_platform s false
      scalar_mtimecmp0_pa 8 Hregions_s ltac:(lia) Hnonwrap Hvalid)
    as [trace Hrun].
  rewrite scalar_mtimecmp0_json_pma_check in Hrun.
  assert (Haligned : Sail.is_aligned_paddr (ST.Physaddr scalar_mtimecmp0_pa) 8 = true).
  { unfold Sail.is_aligned_paddr, scalar_mtimecmp0_pa. vm_compute. reflexivity. }
  subst info. rewrite Haligned in Hrun.
  exists trace. eapply (sail_run_embed (with_registers reject_effects)
    (sail_scalar_physical_effects bcfg) (fun sr => (sr, mem))) in Hrun.
  - exact Hrun.
  - intros T op sr ans sr' Hop. destruct op;
      cbn [with_registers reject_effects sail_scalar_physical_effects sail_physical_effects
        with_registers_and_bus] in Hop; try discriminate;
      inversion Hop; subst; reflexivity.
Qed.

Local Lemma scalar_mtimecmp0_split_aligned exp spl :
  Z.rem (bv_unsigned scalar_mtimecmp0_pa) 8 = 0 ->
  Sail.split_misaligned (ST.Physaddr scalar_mtimecmp0_pa) 8 exp spl = ST.returnM (1, 8).
Proof. apply ScalarAccessBoardClintCheckedRead.scalar_clint_split_aligned8. Qed.

Local Lemma scalar_mtimecmp0_register_run_embeds cfg mem A (m : ST.M A)
    s value trace :
  sail_run (with_registers reject_effects) m s value s trace ->
  sail_run (sail_scalar_physical_effects cfg) m (s, mem) value (s, mem) trace.
Proof.
  apply (sail_run_embed (with_registers reject_effects)
    (sail_scalar_physical_effects cfg) (fun sr => (sr, mem))).
  intros T oc sr ans sr' H. destruct oc; try discriminate H;
    cbn [with_registers reject_effects] in H; injection H as <- <-; reflexivity.
Qed.

Local Lemma scalar_mtimecmp0_within_clint s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr scalar_mtimecmp0_pa) 8) s true s tr.
Proof.
  intro Hhart. eexists. unfold Sail.within_clint, scalar_mtimecmp0_pa.
  eapply SailRunNext; [reflexivity |].
  cbn beta zeta. rewrite Hhart. vm_compute. constructor.
Qed.

(** On the concrete board, the aperture check for mtimecmp[0] succeeds at
    hart zero. The actual generated CLINT reader supplies the W8 result. *)
Theorem scalar_sail_board_mtimecmp0_within_mmio_readable `{FloatOps}
    bcfg s mem :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.within_mmio_readable (ST.Physaddr scalar_mtimecmp0_pa) 8)
    (s, mem) true (s, mem) tr.
Proof.
  intro Hhart. destruct (scalar_mtimecmp0_within_clint s Hhart) as [tc Hclint].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg mem _ _ _ _ _ _ Hclint) as Hclint'.
  exists (tc ++ []). unfold Sail.within_mmio_readable. cbn [Sail.get_config_rvfi].
  unfold ST.Defs.or_boolM at 1. eapply sail_run_bind; [exact Hclint' |].
  cbn beta iota zeta. constructor.
Qed.

Theorem scalar_sail_board_mtimecmp0_checked_read `{FloatOps}
    bcfg st s mem priv pbmt info tpma tpmp tmmio :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) pbmt priv
      (ST.Physaddr scalar_mtimecmp0_pa) 8 false)
    (s, mem) (Values.Ok info) (s, mem) tpma ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmpCheck (ST.Physaddr scalar_mtimecmp0_pa) 8 (ST.Load ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.within_mmio_readable (ST.Physaddr scalar_mtimecmp0_pa) 8)
    (s, mem) true (s, mem) tmmio ->
  exists trace, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.checked_mem_read (ST.Load ST.Data) pbmt priv
      (ST.Physaddr scalar_mtimecmp0_pa) 8 false false false false)
    (s, mem) (Values.Ok (clint_get_mtimecmp st 0, tt)) (s, mem) trace.
Proof.
  intros Hhart Hclint Hpma Hpmp Hmmio.
  destruct (sail_clint_mtimecmp0_w8_board_observation st s Hhart Hclint)
    as [tread [Hread _]].
  pose proof (scalar_mtimecmp0_register_run_embeds bcfg mem _ _ _ _ _ Hread) as Hread'.
  eapply sail_checked_mem_read_clint_w8_success with
      (info := info) (tpma := tpma) (tpmp := tpmp) (tmmio := tmmio)
      (tread := tread).
  - intros T e [regs physical]. cbn [sail_scalar_physical_effects sail_physical_effects
      with_registers_and_bus]. reflexivity.
  - unfold Sail.is_aligned_paddr, scalar_mtimecmp0_pa. vm_compute. reflexivity.
  - exact Hpma.
  - apply scalar_mtimecmp0_split_aligned. vm_compute. reflexivity.
  - exact Hpmp.
  - exact Hmmio.
  - exact Hread'.
Qed.

Theorem scalar_sail_board_mtimecmp0_checked_read_from_table `{FloatOps}
    bcfg st s mem priv tpmp tmmio :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmpCheck (ST.Physaddr scalar_mtimecmp0_pa) 8 (ST.Load ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.within_mmio_readable (ST.Physaddr scalar_mtimecmp0_pa) 8)
    (s, mem) true (s, mem) tmmio ->
  exists trace, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.checked_mem_read (ST.Load ST.Data) ST.PBMT_PMA priv
      (ST.Physaddr scalar_mtimecmp0_pa) 8 false false false false)
    (s, mem) (Values.Ok (clint_get_mtimecmp st 0, tt)) (s, mem) trace.
Proof.
  intros Hhart Hclint Htable Hpmp Hmmio.
  set (info := ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0).
  destruct (@scalar_mtimecmp0_pma_register_run H bcfg s mem info Htable eq_refl)
    as [tpma Hpmarun].
  assert (Hcheck : sail_run (sail_scalar_physical_effects bcfg)
      (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv
        (ST.Physaddr scalar_mtimecmp0_pa) 8 false)
      (s, mem) (Values.Ok info) (s, mem) (tpma ++ [] )%list).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpmarun |].
    cbn beta iota zeta. constructor. }
  eapply scalar_sail_board_mtimecmp0_checked_read with (info := info)
      (tpma := tpma ++ []) (tpmp := tpmp) (tmmio := tmmio).
  - exact Hhart.
  - exact Hclint.
  - exact Hcheck.
  - exact Hpmp.
  - exact Hmmio.
Qed.

(** Strip the checked-read metadata while retaining the real address
    translation and generated CLINT value in translate_and_read_value. *)
Theorem scalar_sail_board_mtimecmp0_translate_and_read_value `{FloatOps}
    bcfg st s mem priv ttranslate info tpma tpmp tmmio :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translateAddr (ST.Virtaddr scalar_mtimecmp0_pa) (ST.Load ST.Data) priv)
    (s, mem)
    (Values.Ok (ST.Physaddr scalar_mtimecmp0_pa, ST.PBMT_PMA, tt)) (s, mem) ttranslate ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv
      (ST.Physaddr scalar_mtimecmp0_pa) 8 false)
    (s, mem) (Values.Ok info) (s, mem) tpma ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmpCheck (ST.Physaddr scalar_mtimecmp0_pa) 8 (ST.Load ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.within_mmio_readable (ST.Physaddr scalar_mtimecmp0_pa) 8)
    (s, mem) true (s, mem) tmmio ->
  exists trace, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translate_and_read_value (ST.Virtaddr scalar_mtimecmp0_pa) 8 (ST.Load ST.Data)
      {| ST.AccessInfo_eff_privilege := priv;
         ST.AccessInfo_pmlen := 0;
         ST.AccessInfo_as_guest := false |} false false false)
    (s, mem)
    (Values.Ok (ST.Physaddr scalar_mtimecmp0_pa, clint_get_mtimecmp st 0))
    (s, mem) (ttranslate ++ trace)%list.
Proof.
  intros Hhart Hclint Htranslate Hpma Hpmp Hmmio.
  destruct (scalar_sail_board_mtimecmp0_checked_read bcfg st s mem priv ST.PBMT_PMA
    info tpma tpmp tmmio Hhart Hclint Hpma Hpmp Hmmio) as [tread Hchecked].
  pose proof (sail_mem_read_from_checked_scalar (sail_scalar_physical_effects bcfg)
    scalar_mtimecmp0_pa 8 priv ST.PBMT_PMA (s, mem) (clint_get_mtimecmp st 0)
    tread Hchecked) as Hread.
  exists (tread ++ []). unfold Sail.translate_and_read_value.
  eapply sail_run_bind with (tr1 := ttranslate) (tr2 := tread ++ []);
    [exact Htranslate |].
  cbn beta iota zeta. cbn [ST.AccessInfo_eff_privilege].
  eapply sail_run_bind with (tr1 := tread) (tr2 := []); [exact Hread | constructor].
Qed.

Theorem scalar_sail_board_mtimecmp0_translate_and_read_value_from_table `{FloatOps}
    bcfg st s mem priv ttranslate tpmp tmmio :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translateAddr (ST.Virtaddr scalar_mtimecmp0_pa) (ST.Load ST.Data) priv)
    (s, mem)
    (Values.Ok (ST.Physaddr scalar_mtimecmp0_pa, ST.PBMT_PMA, tt)) (s, mem) ttranslate ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmpCheck (ST.Physaddr scalar_mtimecmp0_pa) 8 (ST.Load ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.within_mmio_readable (ST.Physaddr scalar_mtimecmp0_pa) 8)
    (s, mem) true (s, mem) tmmio ->
  exists trace, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translate_and_read_value (ST.Virtaddr scalar_mtimecmp0_pa) 8 (ST.Load ST.Data)
      {| ST.AccessInfo_eff_privilege := priv;
         ST.AccessInfo_pmlen := 0;
         ST.AccessInfo_as_guest := false |} false false false)
    (s, mem)
    (Values.Ok (ST.Physaddr scalar_mtimecmp0_pa, clint_get_mtimecmp st 0))
    (s, mem) (ttranslate ++ trace)%list.
Proof.
  intros Hhart Hclint Htable Htranslate Hpmp Hmmio.
  set (info := ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0).
  destruct (@scalar_mtimecmp0_pma_register_run H bcfg s mem info Htable eq_refl)
    as [tpma Hpmarun].
  assert (Hcheck : sail_run (sail_scalar_physical_effects bcfg)
      (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv
        (ST.Physaddr scalar_mtimecmp0_pa) 8 false)
      (s, mem) (Values.Ok info) (s, mem) (tpma ++ [] )%list).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpmarun |].
    cbn beta iota zeta. constructor. }
  eapply scalar_sail_board_mtimecmp0_translate_and_read_value with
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

(** The generated virtual wrapper accepts the actual trigger, translation,
    and post-translation register runs, and returns the mtimecmp value. *)
Theorem scalar_sail_board_mtimecmp0_vmem_read_addr {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    st (va : ST.virtaddr) (ai : ST.AccessInfo) (state : S)
    priv post_priv paged tpriv tpaging ttranslate tpost :
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    state priv state tpriv ->
  Sail.match_memory_trigger_before priv
    (ST.TriggerAddress (ST.TriggerAddress_Load, Sail.bits_of_virtaddr va, 8))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Load ST.Data) false = None ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) 8 = ST.returnM (8, 0) ->
  (paged && (0 >? 0))%bool = false ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    state paged state tpaging ->
  sail_run handle
    (Sail.translate_and_read_value va 8 (ST.Load ST.Data) ai false false false)
    state (Values.Ok (ST.Physaddr scalar_mtimecmp0_pa, clint_get_mtimecmp st 0))
    state ttranslate ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    state post_priv state tpost ->
  Sail.match_memory_trigger_after post_priv
    (ST.TriggerLoadData (@existT Z
      (fun width => (mword 64 * mword (8 * width) * Z)%type) 8
      (Sail.bits_of_virtaddr va, clint_get_mtimecmp st 0, 8)))
    (Sail.access_is_gva ai) = ST.returnM tt ->
  exists trace, sail_run handle
    (Sail.vmem_read_addr va 8 (ST.Load ST.Data) ai false false false)
    state (Values.Ok (clint_get_mtimecmp st 0)) state trace.
Proof.
  intros Hpriv Hbefore Hmisaligned Hsplit Hsingle Hpaging Hread Hpost Hafter.
  destruct (sail_vmem_read_addr_single_fragment handle no_extra va W8 ai
    (ST.Physaddr scalar_mtimecmp0_pa) (clint_get_mtimecmp st 0) state state priv post_priv
    paged 8 0 tpriv tpaging ttranslate tpost
    Hpriv Hbefore Hmisaligned Hsplit Hsingle Hpaging Hread Hpost Hafter)
    as [trace [Hrun _]].
  exists trace. exact Hrun.
Qed.

(** End-to-end generated Bare W8 read setup. Only the data PMP allow decision
    is supplied from the source policy; the PMA check, generated CLINT value,
    and complete [vmem_read_addr] control flow are constructed here. *)
Theorem scalar_sail_board_bare_mtimecmp0_virtual_read_from_profile `{FloatOps}
    bcfg st h s rs (imm : mword 12) :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let mem := mkSailPhysicalMemory (sys_rom st) (sys_ram st) in
  bv_add (read_xreg h rs) (sext64 imm) = scalar_mtimecmp0_pa ->
  eff = PrivM ->
  R_hart h s ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint st) s ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff scalar_mtimecmp0_pa W8 AccLoad = true ->
  exists info_trace address_trace paging_trace virtual_trace,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.default_access_info (ST.Load ST.Data)) (s, mem)
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} (s, mem) info_trace /\
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm)
        (ST.Load ST.Data)
        {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
           ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} 8)
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr scalar_mtimecmp0_pa))
      (s, mem) address_trace /\
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.is_vmem_active (pmp_sail_priv eff)) (s, mem) false (s, mem) paging_trace /\
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.vmem_read_addr (ST.Virtaddr scalar_mtimecmp0_pa) 8 (ST.Load ST.Data)
        {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
           ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} false false false)
      (s, mem) (Values.Ok (clint_get_mtimecmp (sys_clint st) 0)) (s, mem) virtual_trace.
Proof.
  intros cs eff mem Hva Hmachine Hrelated Hstatus Hpaging HS Hpmm Hhart Hclint Htable
    Hlegal Hallow.
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
                ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  destruct (scalar_sail_board_bare_mtimecmp0_access_setup bcfg h s mem rs imm
    Hva Hmachine Hrelated Hstatus Hpaging HS Hpmm)
    as (ti & ta & tactive & Hinfo & Haddress & Hpaging_run & Haligned & Hmisaligned &
      Hsplit & Hsingle).
  assert (Hinact : translation_active cs eff = false) by (rewrite Hmachine; reflexivity).
  destruct (sail_scalar_translate_bare bcfg cs eff scalar_mtimecmp0_pa
      (ST.Load ST.Data) s mem Hpaging Hinact eq_refl) as (ttranslate & Htranslate).
  destruct (scalar_mtimecmp0_pmp_allow_from_source bcfg cs s (sys_rom st) (sys_ram st)
      eff (R_hart_pmp _ _ Hrelated) Hlegal Hallow) as (tpmp & Hpmp_run).
  destruct (scalar_sail_board_mtimecmp0_within_mmio_readable bcfg s mem Hhart)
    as (tmmio & Hmmio).
  destruct (scalar_sail_board_mtimecmp0_translate_and_read_value_from_table bcfg
      (sys_clint st) s mem (pmp_sail_priv eff) ttranslate tpmp tmmio
      Hhart Hclint Htable Htranslate Hpmp_run Hmmio)
    as (tread & Hvalue).
  set (priv_reg := ST.R_Privilege ST.cur_privilege).
  set (priv := ST.register_lookup priv_reg s).
  assert (Hpriv_exists : exists tpriv, sail_run (sail_scalar_physical_effects bcfg)
      (ST.Defs.read_reg priv_reg) (s, mem) priv (s, mem) tpriv).
  { unfold priv. eexists. eapply SailRunNext; [reflexivity | constructor]. }
  destruct Hpriv_exists as (tpriv & Hpriv).
  assert (Htrigger_before : Sail.match_memory_trigger_before priv
      (ST.TriggerAddress (ST.TriggerAddress_Load,
        Sail.bits_of_virtaddr (ST.Virtaddr scalar_mtimecmp0_pa), 8))
      (Sail.access_is_gva ai) = ST.returnM None).
  { unfold Sail.match_memory_trigger_before. rewrite sail_sdtrig_disabled. reflexivity. }
  assert (Htrigger_after : Sail.match_memory_trigger_after priv
      (ST.TriggerLoadData (@existT Z
        (fun width => (mword 64 * mword (8 * width) * Z)%type) 8
        (Sail.bits_of_virtaddr (ST.Virtaddr scalar_mtimecmp0_pa),
          clint_get_mtimecmp (sys_clint st) 0, 8)))
      (Sail.access_is_gva ai) = ST.returnM tt).
  { unfold Sail.match_memory_trigger_after. rewrite sail_sdtrig_disabled. reflexivity. }
  destruct (scalar_sail_board_mtimecmp0_vmem_read_addr
      (sail_scalar_physical_effects bcfg)
      ltac:(intros T e [sr physical]; cbn [sail_scalar_physical_effects
        sail_physical_effects with_registers_and_bus]; reflexivity)
      (sys_clint st) (ST.Virtaddr scalar_mtimecmp0_pa) ai (s, mem)
      priv priv false tpriv tactive (ttranslate ++ tread) tpriv
      Hpriv Htrigger_before Hmisaligned Hsplit Hsingle Hpaging_run
      Hvalue Hpriv Htrigger_after)
    as (virtual_trace & Hvirtual).
  exists ti, ta, tactive, virtual_trace. repeat split; try assumption.
Qed.

(** A RAM fetch/walk prefix followed by this exact transaction has one
    CLINT projection, with no extra device traffic from the prefix. *)
Theorem scalar_sail_board_mtimecmp0_route_append ram_size sys s prefix :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  Forall (fun txn => req_in_range 0x80000000 ram_size (fst txn) = true) prefix ->
  bus_txns_step
    (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
    prefix sys sys ->
  bus_txns_step
    (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
    (prefix ++ [(BusLoad scalar_mtimecmp0_pa W8 RData,
      BusOk (clint_get_mtimecmp (sys_clint sys) 0))]) sys sys /\
  board_mmio_trace (sail_rva20s64_board_config ram_size)
    (prefix ++ [(BusLoad scalar_mtimecmp0_pa W8 RData,
      BusOk (clint_get_mtimecmp (sys_clint sys) 0))]) =
    [(BusLoad scalar_mtimecmp0_pa W8 RData,
      BusOk (clint_get_mtimecmp (sys_clint sys) 0))].
Proof.
  intros Hhart Hclint Hram Hprefix.
  destruct (sail_clint_mtimecmp_w8_load_agrees reject_effects (sys_clint sys) s Hhart Hclint)
    as [t_device [_ Hdevice]].
  assert (Hload_route : bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0)
      (BusLoad scalar_mtimecmp0_pa W8 RData) sys
      (BusOk (clint_get_mtimecmp (sys_clint sys) 0)) sys).
  { replace sys with
      (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys)
        (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))
      at 3 by (destruct sys; reflexivity).
    eapply Route_CLINT.
    - unfold req_in_range, scalar_mtimecmp0_pa, sail_rva20s64_board_config.
      vm_compute. reflexivity.
    - exact Hdevice. }
  assert (Hdevice_route : bus_txns_step
      (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
      [(BusLoad scalar_mtimecmp0_pa W8 RData,
        BusOk (clint_get_mtimecmp (sys_clint sys) 0))] sys sys).
  { econstructor; [exact Hload_route|constructor]. }
  split; [eapply bus_txns_step_append; eassumption|].
  rewrite board_mmio_trace_app.
  rewrite (sail_board_ram_traffic_projects_empty ram_size prefix Hram).
  rewrite app_nil_l. unfold board_mmio_trace, scalar_mtimecmp0_pa.
  cbn [flat_map board_mmio_transaction board_device_request req_in_sail_sig_range req_in_range
    sail_rva20s64_board_config vb_clint_base vb_clint_size width_bytes_Z width_bytes].
  vm_compute. reflexivity.
Qed.
