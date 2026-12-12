(** * Successful translated CLINT-low plus memory/SIG-high split-load body *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaTranslatedRangePairLoadBody
  ScalarAccessBoardExactPmaTranslatedWordPairLoadBody
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  Sv39EquivPmpScan
  ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighRamFromWalk
  ScalarAccessBoardExactPmaTranslatedClintRamFldBody
  ScalarAccessBoardExactPmaClintTranslatedSplitLoadHighBootRomSetup
  ScalarAccessBoardExactPmaClintTranslatedSplitLoadHighSigSetup
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedBootRomLoadSource
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  SailScalarPhysicalBus.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Local Lemma scalar_exact_board_translated_range_pair_body_weaken {sys h w imm rs tlb_data P Q} :
  (forall bytes trace devices, P bytes trace devices -> Q bytes trace devices) ->
  scalar_exact_board_translated_range_pair_body sys h w imm rs tlb_data P ->
  scalar_exact_board_translated_range_pair_body sys h w imm rs tlb_data Q.
Proof.
  intros Hweaken Hbody. unfold scalar_exact_board_translated_range_pair_body in *.
  intros body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols.
  destruct (Hbody body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols)
    as (translated & bytes & trace & devices & tinfo & taddr & tread &
      Hresult & Hlength & Hinfo & Haddress & Hread & Hload & Hbus & Hprojection &
      Hrelated & Hcache' & Hframe).
  exists translated, bytes, trace, devices, tinfo, taddr, tread.
  split; [apply Hweaken; exact Hresult|].
  intuition eauto.
Qed.

Local Lemma scalar_exact_board_translated_word_pair_body_as_range {sys h imm rs tlb_data P} :
  scalar_exact_board_translated_word_pair_body sys h imm rs tlb_data P ->
  scalar_exact_board_translated_range_pair_body sys h W8 imm rs tlb_data P.
Proof. intros H. exact H. Qed.

Theorem scalar_exact_board_clint_translated_first_load_high_success_route_body
    h sys (imm : mword 12) (rs : reg_id) pa_low pa_high second
    walk_low walk_high tlb_mid tlb' :
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs (hart_tlb h) (hart_priv h) AccLoad va walk_low
    (TransOk pa_low tlb_mid) ->
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true ->
  translate_addr_direct cfg cs tlb_mid (hart_priv h) AccLoad (fst second) walk_high
    (TransOk pa_high tlb') ->
  ((pa_high = scalar_sig_version_load_pa /\
      pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true) \/
   (pa_high = scalar_boot_rom_load_pa /\
      pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true) \/
   (scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_high 4 pma_ram_attrs) = None /\
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high 4 = true /\
      scalar_source_single_hart sys)) ->
  bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) ->
  bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys) ->
  bus_txns_step bus walk_low sys sys ->
  bus_txns_step bus walk_high sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_range_pair_body sys h W8 imm rs tlb'
    (fun _ _ devices =>
      (exists vlow, devices = [(BusLoad pa_low W4 RData, BusOk vlow)]) \/
      (exists vlow, devices = [(BusLoad pa_low W4 RData, BusOk vlow);
        scalar_sig_version_load_txn])).
Proof.
  intros va cs priv eff Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low
    Hnative_low Hallow_low Hsrc_high Hclass Hram_low Hram_high Hroute_low Hroute_high
    Hpaging Hsatp Hstatus Hlegal.
  destruct Hclass as [[Hsig Hsigpmp] | [[Hrom Hrompmp] | [Hramcheck [Hramrange Hsingle]]]].
  - subst pa_high.
    pose proof (scalar_exact_board_clint_translated_high_sig_word_pair_body
      h sys imm rs pa_low second walk_low walk_high tlb_mid tlb'
      Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low Hnative_low Hallow_low
      Hsrc_high Hsigpmp Hram_low Hram_high Hroute_low Hroute_high
      Hpaging Hsatp Hstatus Hlegal)
      as Hbody.
    pose proof (scalar_exact_board_translated_word_pair_body_as_range Hbody) as Hrangebody.
    eapply (scalar_exact_board_translated_range_pair_body_weaken
      (P := fun bytes trace devices => exists vlow,
        bytes = word_to_le_bytes W4 vlow ++
          word_to_le_bytes W4 (bv_zero_extend 64 (Z_to_bv 32 0x10001)) /\
        trace = walk_low ++ (BusLoad pa_low W4 RData, BusOk vlow) ::
          walk_high ++ [(BusLoad scalar_sig_version_load_pa W4 RData, BusOk
            (bv_zero_extend 64 (Z_to_bv 32 0x10001)))] /\
        devices = [(BusLoad pa_low W4 RData, BusOk vlow); scalar_sig_version_load_txn])
      (Q := fun _ _ devices =>
        (exists vlow, devices = [(BusLoad pa_low W4 RData, BusOk vlow)]) \/
        (exists vlow, devices = [(BusLoad pa_low W4 RData, BusOk vlow);
          scalar_sig_version_load_txn]))).
    + intros bytes trace devices Hsource.
      destruct Hsource as [vlow [Hbytes [Htrace Hdevices]]].
      right. exists vlow. exact Hdevices.
    + exact Hrangebody.
  - subst pa_high.
    pose proof (scalar_exact_board_clint_translated_high_boot_rom_word_pair_body
      h sys imm rs pa_low second walk_low walk_high tlb_mid tlb'
      Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low Hnative_low Hallow_low
      Hsrc_high Hrompmp Hram_low Hram_high Hroute_low Hroute_high
      Hpaging Hsatp Hstatus Hlegal)
      as Hbody.
    pose proof (scalar_exact_board_translated_word_pair_body_as_range Hbody) as Hrangebody.
    eapply (scalar_exact_board_translated_range_pair_body_weaken
      (P := fun bytes trace devices => exists vlow,
        bytes = word_to_le_bytes W4 vlow ++ scalar_boot_rom_load_bytes sys /\
        trace = walk_low ++ (BusLoad pa_low W4 RData, BusOk vlow) ::
          walk_high ++ [scalar_boot_rom_load_txn sys] /\
        devices = [(BusLoad pa_low W4 RData, BusOk vlow)])
      (Q := fun _ _ devices =>
        (exists vlow, devices = [(BusLoad pa_low W4 RData, BusOk vlow)]) \/
        (exists vlow, devices = [(BusLoad pa_low W4 RData, BusOk vlow);
          scalar_sig_version_load_txn]))).
    + intros bytes trace devices [vlow [Hbytes [Htrace Hdevices]]].
      left. exists vlow. exact Hdevices.
    + exact Hrangebody.
  - pose proof (scalar_exact_board_clint_translated_split_load_ram_high_body
      h sys imm rs pa_low pa_high second walk_low walk_high tlb_mid tlb'
      Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low Hnative_low Hallow_low
      Hsrc_high Hramcheck Hramrange Hsingle Hram_low Hram_high Hroute_low
      Hpaging Hsatp Hstatus Hlegal)
      as Hbody.
    eapply (scalar_exact_board_translated_range_pair_body_weaken
      (P := fun _ _ devices =>
        exists vlow, devices = [(BusLoad pa_low W4 RData, BusOk vlow)])
      (Q := fun _ _ devices =>
        (exists vlow, devices = [(BusLoad pa_low W4 RData, BusOk vlow)]) \/
        (exists vlow, devices = [(BusLoad pa_low W4 RData, BusOk vlow);
          scalar_sig_version_load_txn]))).
    + intros bytes trace devices [vlow Hdevices]. left. exists vlow. exact Hdevices.
    + exact Hbody.
Qed.
