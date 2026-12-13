(** * Connect successful translated native CLINT reads to scalar load execution *)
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
  ScalarAccessBoardExactPmaClintTranslatedAlignedLoadSuccessFromWalk
  ScalarAccessBoardExactPmaTranslatedMmioProjection BoardMmioTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma scalar_load_bytes_reconstruct_payload w
    (payload : bv (Z.to_N (8 * width_bytes_Z w))) :
  Z_to_bv (Z.to_N (8 * width_bytes_Z w))
    (little_endian_to_bv 8 (word_to_le_bytes w (bv_zero_extend 64 payload))) = payload.
Proof.
  unfold word_to_le_bytes.
  destruct w; cbv [width_bytes_Z width_bytes] in payload |- *;
    rewrite bv_zero_extend_unsigned by lia.
  - exact (Z_to_bv_little_endian_to_bv_to_little_endian 8 1 8 payload ltac:(lia) eq_refl).
  - exact (Z_to_bv_little_endian_to_bv_to_little_endian 16 2 8 payload ltac:(lia) eq_refl).
  - exact (Z_to_bv_little_endian_to_bv_to_little_endian 32 4 8 payload ltac:(lia) eq_refl).
  - exact (Z_to_bv_little_endian_to_bv_to_little_endian 64 8 8 payload ltac:(lia) eq_refl).
Qed.

Theorem scalar_exact_board_clint_aligned_paged_load_setup
    h sys s w (imm : mword 12) (rs : reg_id) pa walk tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let width := width_bytes_Z w in
  scalar_clint_window pa width ->
  ~ scalar_clint_native_register_rejected pa w ->
  is_aligned va w = true ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys ->
  R_hart h s ->
  R_clint_hart_zero (sys_clint sys) s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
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
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  exists translated v ti ta tr,
    let bytes := word_to_le_bytes w v in
    let response := (BusLoad pa w RData, BusOk v) in
    let txns := walk ++ [response] in
    let payload := Z_to_bv (Z.to_N (8 * width)) (little_endian_to_bv 8 bytes) in
    sail_run handle (Sail.default_access_info (ST.Load ST.Data))
      (s, mem) ai (s, mem) ti /\
    sail_run handle
      (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm) (ST.Load ST.Data) ai width)
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (s, mem) ta /\
    sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok payload) (translated, mem) tr /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w txns
      (LoadOk bytes tlb') /\
    bus_txns_step (bus_route_step board (MasterHart 0)) txns sys sys /\
    board_mmio_trace board txns = [response] /\
    sail_clint_transaction 0x02000000 0xC0000 (BusLoad pa w RData) (sys_clint sys) =
      (BusOk v, sys_clint sys) /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r s).
Proof.
  intros cs priv tlb eff va ram mem ai width Hwindow Haccept Halign Hactive Hsource
    Hram Hroute Hhart Hclint Hcache Hpaging Hsatp Hstatus HS Hpmm Hhartid Hregions Hhtif
    Huser Hsse Hpbmt Hlegal Hallow.
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (sail_scalar_access_setup_from_pmm_profile board h s mem false w rs imm
    Hhart Hstatus Hprofile HS Hpmm) as (ti & ta & tp & Hinfo & Haddress & Hpage).
  destruct (scalar_exact_board_clint_aligned_paged_load_success_from_walk h sys s va pa w walk tlb'
    Hwindow Haccept Halign Hactive Hsource Hram Hroute Hhart Hclint Hcache Hpaging Hsatp
    Hhartid Hregions Hhtif Huser Hsse Hpbmt Hlegal Hallow)
    as (translated & tt & p & tr & Htranslate & Hwalk & Hread & Hload & Hbus & Hresponse & Hrelated & Hcache' & Hframe).
  exists translated, (bv_zero_extend 64 p), ti, ta, tr.
  cbv beta zeta.
  split; [exact Hinfo|]. split; [exact Haddress|]. split.
  - change (sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok (Z_to_bv (Z.to_N (8 * width_bytes_Z w))
        (little_endian_to_bv 8 (word_to_le_bytes w (bv_zero_extend 64 p)))))
      (translated, mem) tr).
    exact (eq_ind_r (fun payload => sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok payload) (translated, mem) tr)
      Hread (scalar_load_bytes_reconstruct_payload w p)).
  - split; [exact Hload|]. split; [exact Hbus|]. split.
    + transitivity (board_mmio_trace board [(BusLoad pa w RData, BusOk (bv_zero_extend 64 p))]).
      * exact (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb' va pa AccLoad
          walk [(BusLoad pa w RData, BusOk (bv_zero_extend 64 p))] ram Hsource Hram).
      * now apply scalar_exact_board_clint_singleton_load_projection.
    + exact (conj Hresponse (conj Hrelated (conj Hcache' Hframe))).
Qed.
