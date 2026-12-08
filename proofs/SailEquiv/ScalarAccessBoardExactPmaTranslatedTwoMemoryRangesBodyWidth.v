(** * A matched scalar data phase across translated RAM or boot ROM ranges *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus RamChunks ScalarAccessReadRam ScalarAccessSourceBoardMacro
  ScalarAccessPaging ScalarAccessSetupPmm ScalarMstatusModePreservation
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange ScalarAccessBoardExactPmaTranslatedTwoMemoryRangesFromWalk
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaTranslatedRangePairLoadBody.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_two_memory_ranges_body_width
    from_rom_low from_rom_high h sys (imm : mword 12) (rs : reg_id) pa_low pa_high w len second
    walk_low walk_high tlb_mid tlb' :
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let low_bytes := mem_read_bytes (scalar_exact_board_read_image from_rom_low sys) pa_low len in
  let high_bytes := mem_read_bytes (scalar_exact_board_read_image from_rom_high sys) pa_high (snd second) in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_exact_board_memory_read_range from_rom_low cs eff pa_low len ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad (fst second) walk_high (TransOk pa_high tlb') ->
  scalar_exact_board_memory_read_range from_rom_high cs eff pa_high (snd second) ->
  scalar_source_single_hart sys ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  bus_txns_step bus walk_low sys sys ->
  bus_txns_step bus walk_high sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_range_pair_body sys h w imm rs tlb'
    (fun bytes trace devices => exists reads_low reads_high,
      bytes = low_bytes ++ high_bytes /\
      trace = (walk_low ++ reads_low) ++ (walk_high ++ reads_high) /\
      devices = []).
Proof.
  intros va cs priv tlb eff ram low_bytes high_bytes
    Hmis Hactive Hplan Hsrc_low Hallow_low Hsrc_high Hallow_high Hsingle
    Hram_low Hram_high Hroute_low Hroute_high Hpaging Hsatp Hstatus Hlegal.
  intros body Hhart Hcache HS Hpmm Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  set (mem := mkSailPhysicalMemory (sys_rom sys) ram).
  pose proof (scalar_paging_registers_from_hart h body eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (sail_scalar_access_setup_from_pmm_profile board h body mem false w rs imm
    Hhart Hstatus Hprofile HS Hpmm) as (ti & ta & tp & Hinfo & Haddress & _).
  destruct (scalar_exact_board_translated_two_memory_ranges_from_walks
    from_rom_low from_rom_high h sys body va pa_low pa_high w len second walk_low walk_high tlb_mid tlb'
    Hmis Hactive Hplan Hsrc_low Hallow_low Hsrc_high Hallow_high Hsingle
    Hram_low Hram_high Hroute_low Hroute_high Hhart Hcache Hpaging Hsatp
    Hregions Hhtif (fun _ => Huser) Hsse Hpbmt Hlegal) as
    (mid & translated & tlo & thi & tread & reads_low & reads_high &
      _ & _ & _ & _ & Hread & Hload & Hbus & Hprojection & Hrelated & Hcache' & Hframe).
  exists translated, (low_bytes ++ high_bytes),
    ((walk_low ++ reads_low) ++ (walk_high ++ reads_high)), [], ti, ta, tread.
  split; [exists reads_low, reads_high; repeat split|].
  split.
  { unfold low_bytes, high_bytes. rewrite app_length, !length_mem_read_bytes.
    destruct (scalar_paged_two_range_split va w len second Hplan) as (Hfirst & _ & Hsecond).
    rewrite Hsecond. cbn [snd].
    unfold width_bytes_Z in Hfirst.
    change (len + (width_bytes w - len) = width_bytes w)%nat. clear - Hfirst. lia. }
  exact (conj Hinfo (conj Haddress (conj Hread (conj Hload
    (conj Hbus (conj Hprojection (conj Hrelated (conj Hcache' Hframe)))))))).
Qed.
