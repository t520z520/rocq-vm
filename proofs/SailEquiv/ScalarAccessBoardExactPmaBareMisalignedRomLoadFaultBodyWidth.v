(** * Bare singleton ROM loads rejected by a PMP chunk *)
From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessBoardExactPma ScalarAccessSailPma
  ScalarAccessBoardExactPmaBareLoadDenial ScalarAccessPaging HartStateEquiv
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmpFaultFromWalk
  ScalarAccessBoardExactPmaBootRomReadPermissions
  ScalarAccessBoardExactPmaBootRomLoadPmpRangeFaultSource
  ScalarAccessBoardExactPmaBootRomLoadPmpRangeFault.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_bare_misaligned_rom_load_fault_body_width h sys va fault w :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  is_aligned va w = false ->
  translation_active cs eff = false ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_memory_range_pmp_denied true cs eff va (width_bytes w) fault ->
  scalar_exact_board_translated_load_access_fault_body sys h va fault w (hart_tlb h)
    (fun _ devices => devices = []).
Proof.
  intros cs priv eff Halign Hbare Hpaging Hsatp Hlegal [Hrange Hdenied].
  set (tlb := hart_tlb h).
  assert (Htranslate : translate_addr_direct cfg cs tlb priv AccLoad va [] (TransOk va tlb)).
  { now apply TransDirect_Bare. }
  destruct (scalar_exact_board_boot_rom_read_permissions va (width_bytes w) Hrange)
    as (Hpma & Hvalid & Hnowrap).
  assert (Hlen : (1 <= width_bytes w <= 8)%nat) by (destruct w; cbn; lia).
  destruct (scalar_exact_board_boot_rom_read_pmp_fault_source translate_addr_direct
    cs priv tlb tlb sys va va (width_bytes w) [] [] fault Htranslate Hpma Hlen Hdenied Hrange Hnowrap)
    as (reads & prefix & Hranges & Hchunks & Hroute & Hempty & _ & _).
  cbn [app] in Hranges. rewrite scalar_bare_load_chunk_fault_address in Hranges.
  intros body Hhart Hcache Hhartid Hclint [Htable Hhtif Huser Hsse Hpbmt].
  assert (Hregions : Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) body)).
  { rewrite Htable. exact (proj1 (scalar_exact_board_pma_tables_agree 0x80000000 ltac:(lia))). }
  destruct (scalar_exact_board_boot_rom_load_pmp_range_fault_agrees translate_addr_direct
    cs priv tlb tlb body (sys_rom sys) (sys_ram sys) va va fault (width_bytes w) [] reads
    Hlen Htranslate Hpma Hdenied Hchunks Hregions (R_hart_pmp _ _ Hhart)
    Hlegal Hvalid Hrange Hnowrap Hhtif) as (tread & _ & Hread).
  pose proof (scalar_paging_registers_from_hart h body eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (scalar_exact_board_bare_single_fragment_load_physical_fault 0x80000000
    cs priv tlb body (sys_rom sys) (sys_ram sys) va fault w reads tread
    Halign Hprofile Hbare Hranges Hread) as (trace & Hload & Hvirtual).
  exists body, reads, [], trace.
  split; [reflexivity|]. split; [exact Hvirtual|].
  split; [exact Hload|]. split; [exact Hroute|]. split; [exact Hempty|].
  replace (set_tlb h tlb) with h by (unfold tlb; destruct h; reflexivity).
  exact (conj Hhart (conj Hcache (fun _ _ => eq_refl))).
Qed.
