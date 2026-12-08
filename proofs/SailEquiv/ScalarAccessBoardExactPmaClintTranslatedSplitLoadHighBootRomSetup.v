(** * Set up a translated split load reading a CLINT word followed by the boot ROM page word *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv FenceEquiv
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv ClintEquiv_Profile IrqEquivTimerProfile
  ScalarAccessPaging ScalarAccessSetupPmm ScalarAccessPointerMask ScalarMstatusModePreservation
  ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessVirtualRead ScalarAccessVirtualReadPacking
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighBootRomFromWalk
  ScalarAccessBoardExactPmaTranslatedBootRomLoadSource
  ScalarAccessBoardExactPmaTranslatedMmioProjection BoardMmioTrace
  ScalarAccessBoardExactPmaTranslatedWordPairLoadBody ScalarAccessReadRam RamChunks
  ScalarAccessBoardExactPmaClintTranslatedHighRamLoadFragment.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma scalar_clint_word_payload_unsigned (payload : mword 32) :
  bv_unsigned payload = little_endian_to_bv 8 (word_to_le_bytes W4 (bv_zero_extend 64 payload)).
Proof.
  unfold word_to_le_bytes.
  change (bv_unsigned payload = little_endian_to_bv 8
    (bv_to_little_endian 4 8 (bv_unsigned (bv_zero_extend 64 payload)))).
  rewrite bv_zero_extend_unsigned by (change (32 <= 64)%N; lia).
  rewrite little_endian_to_bv_to_little_endian by lia.
  change (bv_unsigned payload = bv_unsigned payload mod 2 ^ 32).
  symmetry. apply Z.mod_small. exact (bv_unsigned_in_range 32 payload).
Qed.

Theorem scalar_exact_board_clint_translated_split_load_high_boot_rom_setup
    h sys s (imm : mword 12) (rs : reg_id) pa_low second walk_low walk_high tlb_mid tlb' :
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let fault_va := fst second in
  let pa_high := scalar_boot_rom_load_pa in
  let allowed_high := pmp_check (csr_pmp cs) eff pa_high W4 AccLoad in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad fault_va walk_high (TransOk pa_high tlb') ->
  allowed_high = true ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk_low sys sys ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk_high sys sys ->
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  (pmp_sail_priv eff = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated vlow ti ta tr,
    let bytes := word_to_le_bytes W4 vlow ++ scalar_boot_rom_load_bytes sys in
    let txns := walk_low ++ (BusLoad pa_low W4 RData, BusOk vlow) ::
      walk_high ++ [scalar_boot_rom_load_txn sys] in
    let payload := Z_to_bv 64 (little_endian_to_bv 8 bytes) in
    sail_run handle (Sail.default_access_info (ST.Load ST.Data))
      (s, mem) ai (s, mem) ti /\
    sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm) (ST.Load ST.Data) ai 8)
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (s, mem) ta /\
    sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) 8 (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok payload) (translated, mem) tr /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 txns
      (LoadOk bytes tlb') /\
    bus_txns_step (bus_route_step board (MasterHart 0)) txns sys sys /\
    board_mmio_trace board txns =
      [(BusLoad pa_low W4 RData, BusOk vlow)] /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r s).
Proof.
  intros va cs priv tlb eff rom ram mem ai high_va pa_high allowed_high
    Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low Haccept_low Hallow_low
    Hsrc_high Hallow_high Hram_low Hram_high Hroute_low Hroute_high
    Hhart Hcache Hpaging Hsatp Hstatus HS Hpmm Hhartid Hclint Hregions Hhtif Huser Hsse Hpbmt Hlegal.
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (sail_scalar_access_setup_from_pmm_profile board h s mem false W8 rs imm
    Hhart Hstatus Hprofile HS Hpmm) as (ti & ta & tp & Hinfo & Haddress & Hpage).
  destruct (scalar_exact_board_clint_translated_first_load_high_boot_rom_success_from_walks
    h sys s va pa_low second walk_low walk_high tlb_mid tlb'
    Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low Haccept_low Hallow_low
    Hsrc_high Hallow_high Hram_low Hram_high Hroute_low Hroute_high
    Hhart Hcache Hpaging Hsatp Hhartid Hclint Hregions Hhtif Huser Hsse Hpbmt Hlegal)
    as (mid & translated & tlo & thi & tread & low & _ & _ & _ & _ &
      Hread & Hload & Hbus & Hprojection & Hrelated & Hcache' & Hframe).
  set (high := scalar_ram_read_payload rom pa_high 4).
  pose proof (scalar_exact_board_ram_high_word_payload_bytes rom pa_high) as Hbytes.
  change (word_to_le_bytes W4 (bv_zero_extend 64 high) = scalar_boot_rom_load_bytes sys) in Hbytes.
  set (low_bytes := word_to_le_bytes W4 (bv_zero_extend 64 low)).
  set (high_bytes := word_to_le_bytes W4 (bv_zero_extend 64 high)).
  assert (Hlow_len : Z.of_nat (length low_bytes) = 4).
  { unfold low_bytes. now rewrite length_word_to_le_bytes. }
  pose proof (scalar_read_join_fragments_bytes W8 4 low high low_bytes high_bytes
    (conj eq_refl eq_refl) Hlow_len (scalar_clint_word_payload_unsigned low)
    (scalar_clint_word_payload_unsigned high)) as Hpacking.
  change (scalar_read_join_fragments 8 4 low high =
    Z_to_bv 64 (little_endian_to_bv 8 (low_bytes ++ high_bytes))) in Hpacking.
  unfold high_bytes in Hpacking. rewrite Hbytes in Hpacking.
  exists translated, (bv_zero_extend 64 low), ti, ta, tread.
  cbv beta zeta. split; [exact Hinfo|]. split; [exact Haddress|]. split.
  - exact (eq_ind (scalar_read_join_fragments 8 4 low high) (fun payload => sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) 8 (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok payload) (translated, mem) tread) Hread _ Hpacking).
  - exact (conj Hload (conj Hbus (conj Hprojection (conj Hrelated (conj Hcache' Hframe))))).
Qed.

Theorem scalar_exact_board_clint_translated_high_boot_rom_word_pair_body
    h sys (imm : mword 12) (rs : reg_id) pa_low second walk_low walk_high tlb_mid tlb' :
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let fault_va := fst second in
  let pa_high := scalar_boot_rom_load_pa in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad fault_va walk_high (TransOk pa_high tlb') ->
  pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk_low sys sys ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk_high sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_word_pair_body sys h imm rs tlb'
    (fun bytes trace devices => exists vlow,
      bytes = word_to_le_bytes W4 vlow ++ scalar_boot_rom_load_bytes sys /\
      trace = walk_low ++ (BusLoad pa_low W4 RData, BusOk vlow) ::
        walk_high ++ [scalar_boot_rom_load_txn sys] /\
      devices = [(BusLoad pa_low W4 RData, BusOk vlow)]).
Proof.
  intros va cs priv tlb eff ram high_va pa_high
    Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low Haccept_low Hallow_low
    Hsrc_high Hallow_high Hram_low Hram_high Hroute_low Hroute_high
    Hpaging Hsatp Hstatus Hlegal.
  intros body Hhart Hcache HS Hpmm Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  destruct (scalar_exact_board_clint_translated_split_load_high_boot_rom_setup
    h sys body imm rs pa_low second walk_low walk_high tlb_mid tlb'
    Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low Haccept_low Hallow_low
    Hsrc_high Hallow_high Hram_low Hram_high Hroute_low Hroute_high
    Hhart Hcache Hpaging Hsatp Hstatus HS Hpmm Hhartid Hclint Hregions Hhtif
    (fun _ => Huser) Hsse Hpbmt Hlegal)
    as (translated & vlow & ti & ta & tr &
      Hinfo & Haddress & Hread & Hload & Hbus & Hprojection & Hrelated & Hcache' & Hframe).
  exists translated, (word_to_le_bytes W4 vlow ++ scalar_boot_rom_load_bytes sys),
    (walk_low ++ (BusLoad pa_low W4 RData, BusOk vlow) ::
      walk_high ++ [scalar_boot_rom_load_txn sys]),
    [(BusLoad pa_low W4 RData, BusOk vlow)], ti, ta, tr.
  split.
  { exists vlow. repeat split. }
  split.
  { unfold scalar_boot_rom_load_bytes.
    now rewrite app_length, length_word_to_le_bytes, length_mem_read_bytes. }
  exact (conj Hinfo (conj Haddress (conj Hread (conj Hload
    (conj Hbus (conj Hprojection (conj Hrelated (conj Hcache' Hframe)))))))).
Qed.
