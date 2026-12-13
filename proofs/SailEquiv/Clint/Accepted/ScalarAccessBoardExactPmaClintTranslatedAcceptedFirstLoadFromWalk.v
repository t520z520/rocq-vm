(** * Accepted first CLINT word from a checked source translation walk *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv FenceEquiv Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessSourceTranslation ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedNativeLoadFragment ClintEquiv_Profile
  ScalarAccessTrapHandler ClockBridge PCBridge.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_clint_accepted_first_word_from_walk
    h sys s va pa walk tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  scalar_clint_window pa 4 ->
  Z.rem (bv_unsigned pa) 4 = 0 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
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
  exists translated translate_trace read_trace (payload : mword 32),
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) translate_trace /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) translate_trace = walk /\
    sail_run handle
      (Sail.translate_and_read_value (ST.Virtaddr va) 4 (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok (ST.Physaddr pa, payload)) (translated, mem)
      (translate_trace ++ (read_trace ++ [])) /\
    sail_clint_transaction 0x02000000 0xC0000 (BusLoad pa W4 RData) (sys_clint sys) =
      (BusOk (bv_zero_extend 64 payload), sys_clint sys) /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r s).
Proof.
  intros cs priv tlb eff rom ram mem ai Hwindow Hrem Haccept Hallow Hsource Hram_walk
    Hhart Hcache Hpaging Hsatp Hhartid Hclint Hregions Hhtif Huser Hsse Hpbmt Hlegal.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h s rom ram AccLoad
    va walk pa tlb' Hhart Hcache Hprofile Sv39PermLoad Huser Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va s ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 s Hsize Hregions)
      (R_hart_pmp _ _ Hhart) Hlegal Hhtif) Hsource Hram_walk)
    as (translated & ttrans & Htranslate & Hwalk_trace & Htranslated & Hcache' & Hframe).
  assert (Hhartid' : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0).
  { rewrite Hframe by discriminate. exact Hhartid. }
  assert (Hregions' : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hregions. }
  assert (Hclint' : R_clint_hart_zero (sys_clint sys) translated).
  { destruct Hclint as [Hmsip Hmtimecmp Hmtime].
    constructor; rewrite Hframe by discriminate; assumption. }
  destruct (scalar_exact_board_clint_translated_native_load_fragment
    va pa W4 cs eff sys sys s translated ai ttrans
    Hwindow Hrem Haccept eq_refl Htranslate Hhartid' Hclint' Hregions'
    (R_hart_pmp _ _ Htranslated) Hlegal Hallow)
    as (payload & tread & Hread & Hresponse).
  exists translated, ttrans, tread, payload.
  exact (conj Htranslate (conj Hwalk_trace
    (conj Hread (conj Hresponse (conj Htranslated (conj Hcache' Hframe)))))).
Qed.
