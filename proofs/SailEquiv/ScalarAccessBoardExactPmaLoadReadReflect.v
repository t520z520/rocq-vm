(** * Connect the observed generated LOAD entry to its source RAM read *)
From Stdlib Require Import List ZArith Program.Equality.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv ScalarAccessDirectTranslationCache
  ScalarMstatusModePreservation ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessSourceRamTrace ScalarAccessReadRam
  ScalarAccessExecuteLoadInversion ScalarAccessBoardExactPmaLoadSetupInversion
  ScalarAccessBoardExactPmaVirtualReadReflect.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_single_fragment_load_read_reflects
    h s rom ram rs (imm : mword 12) w (payload : mword (8 * width_bytes_Z w)) final trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let len := width_bytes w in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)] ->
  (forall walk pa tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle
    (Sail.vmem_read (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) false false false)
    (s, mem) (Values.Ok payload) final trace ->
  exists pa tlb' walk reads translated,
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') /\
    load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w (walk ++ reads)
      (LoadOk (mem_read_bytes ram pa len) tlb') /\
    bus_txns_step bus (walk ++ reads) ram ram /\
    Forall scalar_ram_load_store_success (walk ++ reads) /\
    payload = scalar_ram_read_payload ram pa len /\
    final = (translated, mem) /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated.
Proof.
  intros cs priv eff va mem len Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Hmisaligned Hranges Hphysical Hrun.
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram']. reflexivity. }
  destruct (sail_vmem_read_success_inversion handle Hno_extra _ _ _ _ _ _ _ Hrun)
    as (ai & address & configured & addressed & ti & ta & tr & Hinfo & Haddr & Hread & _).
  destruct (sail_exact_board_load_setup_inversion 0x80000000 h s mem w rs imm
    ai (ST.Ext_DataAddr_OK address) configured addressed ti ta
    Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr)
    as (Hai & Hconfigured & Haddress & Haddressed & _).
  injection Haddress as Haddress.
  subst ai address addressed.
  set (info := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}) in Hread.
  destruct (scalar_exact_board_single_fragment_misaligned_ram_load_reflects
    h s rom ram va w info payload final tr Hhart Hcache Hpaging Hsatp Hcontrols Hlegal
    Hmisaligned Hranges eq_refl Hphysical Hread)
    as (pa & tlb' & walk & reads & translated & twalk & _ & Hsource & _ & _ & Hpair).
  exists pa, tlb', walk, reads, translated. exact (conj Hsource Hpair).
Qed.
