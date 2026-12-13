(** * Connect a translated RAM or ROM low word and SIG version high word to scalar load execution *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessReadRam ScalarAccessSourceBoardMacro SailBridge SailRun PmpEquiv FenceEquiv
  SailPhysicalBus SailScalarPhysicalBus RamChunks HartStateEquiv ClintEquiv_Profile IrqEquivTimerProfile
  ScalarAccessPaging ScalarAccessSetupPmm ScalarAccessPointerMask ScalarMstatusModePreservation
  ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessVirtualRead ScalarAccessVirtualReadPacking
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighSigSuccessFromWalk
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaClintTranslatedHighRamLoadFragment
  ScalarAccessBoardExactPmaTranslatedMmioProjection BoardMmioTrace
  ScalarAccessBoardExactPmaTranslatedWordPairLoadBody ScalarAccessBoardExactPmaTranslationReflect.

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

Theorem scalar_exact_board_translated_memory_low_high_sig_success_body
    from_rom h sys (imm : mword 12) (rs : reg_id) pa_low second walk_low walk_high tlb_mid tlb' :
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let image := scalar_exact_board_read_image from_rom sys in
  let bus := bus_route_step board (MasterHart 0) in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_exact_board_memory_read_range from_rom cs eff pa_low 4 ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad (fst second) walk_high
    (TransOk scalar_sig_version_load_pa tlb') ->
  pmp_check (csr_pmp cs) eff scalar_sig_version_load_pa W4 AccLoad = true ->
  scalar_source_single_hart sys ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  bus_txns_step bus walk_low sys sys ->
  bus_txns_step bus walk_high sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_word_pair_body sys h imm rs tlb'
    (fun bytes trace devices => exists reads_low,
      bytes = mem_read_bytes image pa_low 4 ++ word_to_le_bytes W4 scalar_sig_version_load_value /\
      trace = (walk_low ++ reads_low) ++ (walk_high ++ [scalar_sig_version_load_txn]) /\
      devices = [scalar_sig_version_load_txn]).
Proof.
  intros va cs priv tlb eff ram image bus Hmis Hactive Hplan Hsrc_low Hallow_low
    Hsrc_high Hallow_high Hsingle Hram_low Hram_high Hroute_low Hroute_high
    Hpaging Hsatp Hstatus Hlegal.
  intros body Hhart Hcache HS Hpmm Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  set (mem := mkSailPhysicalMemory (sys_rom sys) ram).
  pose proof (scalar_paging_registers_from_hart h body eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (sail_scalar_access_setup_from_pmm_profile board h body mem false W8 rs imm
    Hhart Hstatus Hprofile HS Hpmm) as (ti & ta & tp & Hinfo & Haddress & Hpage).
  destruct (scalar_exact_board_translated_memory_low_high_sig_success_from_walks
    from_rom h sys body va pa_low second walk_low walk_high tlb_mid tlb'
    Hmis Hactive Hplan Hsrc_low Hallow_low
    Hsrc_high Hallow_high Hsingle Hram_low Hram_high Hroute_low Hroute_high
    Hhart Hhartid Hcache Hpaging Hsatp Hregions Hhtif (fun _ => Huser) Hsse Hpbmt Hlegal)
    as (mid & translated & tlo & thi & tread & reads_low & _ & _ & _ & _ &
      Hread & Hload & Hbus & Hprojection & Hrelated & Hcache' & Hframe).
  set (low := scalar_ram_read_payload image pa_low 4).
  set (high := Z_to_bv 32 0x10001).
  pose proof (scalar_exact_board_ram_high_word_payload_bytes image pa_low) as Hbytes.
  change (word_to_le_bytes W4 (bv_zero_extend 64 low) = mem_read_bytes image pa_low 4) in Hbytes.
  set (low_bytes := word_to_le_bytes W4 (bv_zero_extend 64 low)).
  set (high_bytes := word_to_le_bytes W4 (bv_zero_extend 64 high)).
  assert (Hlow_len : Z.of_nat (length low_bytes) = 4).
  { unfold low_bytes. now rewrite length_word_to_le_bytes. }
  pose proof (scalar_read_join_fragments_bytes W8 4 low high low_bytes high_bytes
    (conj eq_refl eq_refl) Hlow_len (scalar_clint_word_payload_unsigned low)
    (scalar_clint_word_payload_unsigned high)) as Hpacking.
  unfold low_bytes in Hpacking. rewrite Hbytes in Hpacking.
  assert (Hhigh_bytes : high_bytes = word_to_le_bytes W4 scalar_sig_version_load_value).
  { unfold high_bytes, high, scalar_sig_version_load_value.
    f_equal. }
  rewrite Hhigh_bytes in Hpacking.
  change (scalar_read_join_fragments 8 4 low high =
    Z_to_bv 64 (little_endian_to_bv 8 (mem_read_bytes image pa_low 4 ++
      word_to_le_bytes W4 scalar_sig_version_load_value))) in Hpacking.
  exists translated, (mem_read_bytes image pa_low 4 ++ word_to_le_bytes W4 scalar_sig_version_load_value),
    ((walk_low ++ reads_low) ++ (walk_high ++ [scalar_sig_version_load_txn])),
    [scalar_sig_version_load_txn], ti, ta, tread.
  split; [now exists reads_low|].
  split.
  { now rewrite app_length, length_mem_read_bytes, length_word_to_le_bytes. }
  split; [exact Hinfo|]. split; [exact Haddress|]. split.
  - exact (eq_ind (scalar_read_join_fragments 8 4 low high) (fun payload => sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) 8 (ST.Load ST.Data)
        {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
           ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} false false false)
      (body, mem) (Values.Ok payload) (translated, mem) tread) Hread _ Hpacking).
  - exact (conj Hload (conj Hbus (conj Hprojection (conj Hrelated (conj Hcache' Hframe))))).
Qed.
