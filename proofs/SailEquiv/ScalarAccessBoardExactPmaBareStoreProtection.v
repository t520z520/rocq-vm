(** * Relate an aligned Bare STORE protection failure through the virtual write *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge SailIrqUpdate
  IrqEquivTimerProfile HartStateEquiv SailScalarPhysicalBus SailPhysicalBus
  PmpEquiv Sv39EquivPmpScan ScalarAccessBoardExactPma ScalarAccessBoardExactPmaFault
  ScalarAccessBoardExactPmaAddresses ScalarAccessPaging ScalarAccessPointerMask
  ScalarMstatusModePreservation ScalarAccessSetupPmm ScalarAccessBareTranslation
  ScalarAccessExecuteStore ScalarAccessDataPmaAccess ScalarAccessAlignedStorePmpRun
  ScalarAccessAlignedRange ScalarAccessAlignedSource ScalarAccessAlignedPmpDenial
  ScalarAccessTrapHandler ClockBridge MemComposition.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_bare_aligned_store_protection_denied
    sys h s rs1 rs2 (imm : mword 12) w :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let bytes := width_bytes_Z w in
  let value := scalar_store_payload w (read_xreg h rs2) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ctx := scalar_fault_context false false va (Sail.zeros' 5) in
  is_aligned va w = true ->
  translation_active cs eff = false ->
  R_hart h s ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions 0x80000000 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (pmp_check (csr_pmp cs) eff va w AccStore = false \/
   pma_check_access cfg va w AccStore false false = None) ->
  exists info_trace address_trace write_trace,
    sail_run handle (Sail.default_access_info (ST.Store ST.Data))
      (s, mem) ai (s, mem) info_trace /\
    sail_run handle
      (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.sign_extend' 64 imm) (ST.Store ST.Data) ai bytes)
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (s, mem) address_trace /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) bytes value (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s)))
      (s, mem) write_trace /\
    store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) (hart_tlb h)
      va w (word_to_le_bytes w (read_xreg h rs2)) []
      (StoreFault ExcStoreAccessFault va (hart_sbuf h) (hart_tlb h)).
Proof.
  intros cs priv eff va ai bytes value mem ctx Halign Hbare Hhart Hstatus Hpaging HS Hpmm Htable Hlegal Hdenied.
  destruct (sail_scalar_access_setup_from_pmm_profile board h s mem true w rs1 imm
    Hhart Hstatus Hpaging HS Hpmm) as (ti & ta & tactive & Hinfo & Haddress & Hactive).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) (translation_active cs eff) (s, mem) tactive) in Hactive.
  rewrite Hbare in Hactive.
  destruct (sail_scalar_translate_bare board cs eff va (ST.Store ST.Data) s mem
    Hpaging Hbare eq_refl) as (ttrans & Htranslate).
  assert (Hsource : store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) (hart_tlb h)
    va w (word_to_le_bytes w (read_xreg h rs2)) []
    (StoreFault ExcStoreAccessFault va (hart_sbuf h) (hart_tlb h))).
  { unfold store_scalar_using. rewrite Halign, andb_false_r, split_access_chunks_aligned.
    - apply StoreChunks_Fault. eapply StoreChunk_PmpPmaFault with (pa := va); [now apply TransDirect_Bare|exact Hdenied].
    - now apply ScalarAccessAlignedSource.scalar_aligned_remainder. }
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hwidth : 0 < bytes <= 8) by (unfold bytes; destruct w; cbv [width_bytes_Z width_bytes]; lia).
  assert (Hphysical : exists trace,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr va) bytes (pmp_sail_priv eff)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr va, ST.E_SAMO_Access_Fault tt)) (s, mem) trace).
  { destruct (pma_check_access cfg va w AccStore false false) as [attrs|] eqn:Hpma.
    - assert (Hpmp : pmp_check (csr_pmp cs) eff va w AccStore = false)
        by (destruct Hdenied; congruence).
      destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true va
        bytes Hsize Htable Hwidth) as (tpma & Hchecked).
      assert (Hallows : scalar_data_pma_allows s true va bytes).
      { change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
          va bytes AccStore false false = Some attrs) in Hpma.
        cbv beta iota zeta in Hchecked. rewrite Hpma in Hchecked.
        exists tpma. exact Hchecked. }
      exact (sail_aligned_store_pmp_denied_from_board board (sys_rom sys) (sys_ram sys)
        cs s eff va w Halign Hallows (R_hart_pmp _ _ Hhart) Hlegal Hpmp).
    - exact (sail_store_pma_denied_on_exact_board_all_addresses 0x80000000 (sys_rom sys)
        (sys_ram sys) cs s eff va w Hsize Htable Hpma (R_hart_pmp _ _ Hhart) Hlegal). }
  destruct Hphysical as [tphysical Hphysical].
  destruct (sail_bare_aligned_store_fault_address board s mem ai va tactive Hactive)
    as [tfault_address Hfault_address].
  destruct (sail_vmem_write_aligned_store_pmp_denied board s s (sys_rom sys) (sys_ram sys)
    va va w value ai false tactive ttrans tphysical tfault_address
    Halign ltac:(unfold ai, Sail.access_is_gva; destruct eff; reflexivity)
    Hactive Htranslate Hphysical Hfault_address) as [twrite Hwrite].
  exists ti, ta, twrite. exact (conj Hinfo (conj Haddress (conj Hwrite Hsource))).
Qed.
