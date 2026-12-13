(** * Exact generated and source semantics for an aligned Bare device store at the selected width *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  SailIrqUpdate IrqEquivTimerProfile HartStateEquiv ClintEquiv_Profile SailScalarPhysicalBus SailPhysicalBus
  SailScalarPhysicalBusEmbed PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan
  ScalarAccessPmaRangeComposition ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessPaging ScalarAccessPointerMask ScalarMstatusModePreservation ScalarAccessSetupPmm
  ScalarAccessBareTranslation ScalarAccessVirtualWrite ScalarAccessTranslateWrite ScalarAccessGeometry
  ScalarAccessMmioStoreWidth
  ScalarAccessExecuteStore ScalarAccessAlignedRange MemComposition BoardMmioTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Definition scalar_source_device_store_txn (pa : paddr) (w : AccessWidth) (value : word64) : BusTxn :=
  (BusStore pa w (le_bytes_to_word64 (word_to_le_bytes w value)), BusOk (Z_to_bv 64 0)).

Theorem scalar_exact_board_source_bare_device_store cs priv tlb pa w (value : word64) :
  let eff := effective_priv cs priv AccStore in
  eff = PrivM ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  is_aligned pa w = true ->
  split_access_chunks pa w = [(pa, w)] ->
  pma_check_access cfg pa w AccStore false false = Some pma_mmio_attrs ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w value)
    [scalar_source_device_store_txn pa w value] (StoreOk [] tlb).
Proof.
  intros eff Hmachine Hpmp Halign Hsplit Hpma.
  assert (Hinact : translation_active cs eff = false) by (rewrite Hmachine; reflexivity).
  pose proof (TransDirect_Bare cfg cs tlb priv AccStore pa Hinact) as Htranslate.
  assert (Hlength : length (word_to_le_bytes w value) = width_bytes w)
    by apply length_word_to_le_bytes.
  unfold store_scalar_using. rewrite Halign, andb_false_r, Hsplit.
  rewrite <- (app_nil_r [scalar_source_device_store_txn pa w value]).
  eapply StoreChunks_Step with
    (txns1 := [scalar_source_device_store_txn pa w value]) (txns2 := []) (sbuf1 := []) (tlb1 := tlb).
  - rewrite firstn_all2 by lia.
    exact (StoreChunk_IoOk translate_addr_direct cfg cs priv [] tlb pa w
      (word_to_le_bytes w value) [] pa tlb pma_mmio_attrs (Z_to_bv 64 0)
      Htranslate Hpmp Hpma eq_refl eq_refl).
  - constructor.
Qed.

Theorem scalar_exact_board_bare_device_virtual_store `{FloatOps}
    sys h s rs1 rs2 (imm : mword 12) (pa : paddr) w written :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
               ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let bytes := width_bytes_Z w in
  let data := scalar_store_payload w (read_xreg h rs2) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  bv_add (read_xreg h rs1) (sext64 imm) = pa ->
  eff = PrivM ->
  R_hart h s ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions 0x80000000 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  pma_check_range cfg pa bytes AccStore false false = Some pma_mmio_attrs ->
  Sail.is_aligned_paddr (ST.Physaddr pa) bytes = true ->
  (exists trace, sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) bytes)
    (s, mem) true (s, mem) trace) ->
  (exists trace, sail_run handle (Sail.mmio_write (ST.Physaddr pa) bytes data)
    (s, mem) (Values.Ok true) (written, mem) trace) ->
  exists info_trace address_trace write_trace,
    sail_run handle (Sail.default_access_info (ST.Store ST.Data))
      (s, mem) ai (s, mem) info_trace /\
    sail_run handle
      (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.sign_extend' 64 imm) (ST.Store ST.Data) ai bytes)
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr pa)) (s, mem) address_trace /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr pa) bytes data
        (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Ok true) (written, mem) write_trace.
Proof.
  intros cs eff ai bytes data mem Hva Hmachine Hhart Hstatus Hpaging HS Hpmm Htable Hlegal Hallow
    Hpma Haligned [tmmio Hmmio] [tmmio_write Hmmio_write].
  assert (Hbytes : 1 <= bytes <= 8).
  { unfold bytes. destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  destruct (sail_scalar_access_setup_from_pmm_profile board h s mem true w rs1 imm
    Hhart Hstatus Hpaging HS Hpmm) as (ti & ta & tactive & Hinfo & Haddress & Hactive).
  rewrite Hva in Haddress.
  assert (Hinact : translation_active cs eff = false) by (rewrite Hmachine; reflexivity).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) (translation_active cs eff) (s, mem) tactive) in Hactive.
  rewrite Hinact in Hactive.
  destruct (sail_scalar_translate_bare board cs eff pa (ST.Store ST.Data) s mem
    Hpaging Hinact eq_refl) as (ttranslation & Htranslate).
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa bytes
    ltac:(lia) Htable ltac:(lia)) as (tpma_reg & Hpmac).
  cbv beta iota zeta in Hpmac.
  unfold cfg, board in Hpma.
  rewrite Hpma, Haligned in Hpmac.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpmac) as Hpmac_physical.
  set (info := ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0).
  assert (Hcheck : sail_run handle
      (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
        (ST.Physaddr pa) bytes false) (s, mem) (Values.Ok info) (s, mem) (tpma_reg ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma_reg) (tr2 := []); [exact Hpmac_physical|].
    constructor. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa bytes eff AccStore (R_hart_pmp _ _ Hhart) Hlegal ltac:(unfold bv_modulus; lia))
    as (tpmp & Hpmp).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) bytes (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff pa w AccStore))
    (s, mem) tpmp) in Hpmp.
  rewrite Hallow in Hpmp.
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) bytes
    (ST.Phys_Mem_Access_Info_granule_size_exp info) (ST.Phys_Mem_Access_Info_splittable info) =
    ST.returnM (1, bytes)) by reflexivity.
  assert (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs physical]. reflexivity. }
  destruct (sail_mem_write_ea_mmio_single handle Hnoextra pa (pmp_sail_priv eff) ST.PBMT_PMA (s, mem)
    info w (tpma_reg ++ []) tpmp tmmio Haligned Hcheck Hsplit Hpmp Hmmio) as (tea & Hea).
  destruct (sail_checked_mem_write_mmio_single handle Hnoextra pa (pmp_sail_priv eff) ST.PBMT_PMA
    (s, mem) (written, mem) info w data (tpma_reg ++ []) tpmp tmmio tmmio_write
    Haligned Hcheck Hsplit Hpmp Hmmio Hmmio_write) as (tchecked & Hchecked).
  pose proof (sail_translate_and_write_scalar_ram handle pa pa bytes data ai ST.PBMT_PMA tt
    (s, mem) (s, mem) (written, mem) ttranslation tea tchecked Htranslate Hea Hchecked) as Hwrite.
  set (priv := ST.register_lookup (ST.R_Privilege ST.cur_privilege) s).
  assert (Hpriv : exists trace, sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
      (s, mem) priv (s, mem) trace).
  { unfold priv. eexists. eapply SailRunNext; [reflexivity|constructor]. }
  destruct Hpriv as (tpriv & Hpriv).
  destruct (sail_vmem_write_addr_single_fragment handle Hnoextra (ST.Virtaddr pa) w ai data
    (s, mem) (written, mem) priv false (scalar_first_page_bytes (bv_unsigned pa) bytes)
    (bytes - scalar_first_page_bytes (bv_unsigned pa) bytes) tpriv tactive
    (ttranslation ++ tea ++ tchecked) Hpriv
    ltac:(unfold Sail.match_memory_trigger_before; rewrite sail_sdtrig_disabled; reflexivity)
    ltac:(reflexivity) (sail_scalar_page_split pa bytes Hbytes) ltac:(reflexivity) Hactive Hwrite)
    as (trace & Hvirtual & _).
  exists ti, ta, trace.
  exact (conj Hinfo (conj Haddress Hvirtual)).
Qed.
