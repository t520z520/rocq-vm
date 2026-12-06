(** * Encoded LR.D with Sv39 RAM fetch and a data TLB hit *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  BareFetch RamChunks HartStateEquiv MachineRegisterEquiv ClockBridge
  IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessBoardBoundary
  ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessBoardScalarSetup
  ScalarAccessBoardBareFetch ScalarAccessBoardLrMacro ScalarAccessLrEncoding ScalarAccessLrSailDecode
  ScalarAccessBoardBareLrPrepared ScalarAccessBoardAtomicRamPolicy ScalarAccessBoardAtomicGeometry
  ScalarAccessPointerMask ScalarPagingProfilePreservation ScalarAccessPaging SatpModePreservation
  ScalarMstatusModePreservation Sv39EquivPmpScan LrScEquiv MemComposition
  ScalarAccessSourceRamTrace ScalarAccessVirtualRead ScalarAccessDirectTranslationCache FenceEquiv
  ScalarAccessBoardLrCheckedRead ScalarAccessBoardLrReservationState ScalarAccessBoardControls
  ScalarAccessBoardPagedLrMacro ScalarAccessBoardPagedFetchFromSource
  ScalarAccessBoardRamPma Sv39EquivAtomicPermission Sv39EquivWalkBody PmpEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_paged_lr_w8_cached_encoded_macro `{FloatOps} ram_size sys h s step_no
    (aq rl : bool) rd rs1 fetch_pa tlb' walk e :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let raw := ram_word32 ram fetch_pa in
  let hi := bv_add_Z fetch_pa 2 in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) fetch_pa (ram_half ram fetch_pa))
    hi (ram_half ram hi) in
  let fetch_bus := (walk ++ [ram_read_txn ram RFetch (fetch_pa, W2)]) ++
    [ram_read_txn ram RFetch (hi, W2)] in
  let source_insn := I_LR AW8 aq rl rd rs1 in
  let sail_insn := ST.LOADRES (aq, rl, ST.Regidx rs1, 8, ST.Regidx rd) in
  let eff := effective_priv cs priv AccLoad in
  let va := read_xreg h rs1 in
  let pa := pte_compose_paddr (tlb_level e) (tlb_pte e) va in
  let value := scalar_sail_lr_ram_read_value ram pa in
  let transaction := (BusLoad pa W8 RData, BusOk value) in
  let txns := fetch_bus ++ [transaction] in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_reserved := set_reservation h_read (Some pa) in
  let h_write := write_xreg h_reserved rd value in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  tlb_direct_lookup tlb' (satp_asid (csr_satp cs)) va = Some e ->
  pte_check_perm cs eff AccLoad (tlb_pte e) = true ->
  is_aligned va W8 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W8 = true ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa W8 AccLoad = true ->
  translation_active cs priv = true ->
  Z.rem (bv_unsigned (hart_pc h)) 4 = 0 ->
  raw = scalar_lr_d_word aq rl rs1 rd ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch (hart_pc h) walk (TransOk fetch_pa tlb') ->
  bus_txns_step bus walk ram ram ->
  range_contains (vb_ram_base board) (vb_ram_size board) fetch_pa W4 = true ->
  pmp_check (csr_pmp cs) priv fetch_pa W4 AccFetch = true ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final /\
    R_sail_reservation (hart_reservation h_final) final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv raw hi ic fetch_bus
    source_insn sail_insn eff va pa value transaction txns h_read h_reserved h_write retired
    h_final sys_final Hsize Hboundary HS Hwait Hnone Hprofile Hsatp Hstatus Hpmm
    Hlegal Hactive Hcanonical Hlookup Hperm Halign_va Hrange Hpmp
    Hactive_fetch Halign_fetch Hraw Htrans Hwalk Hrange_fetch Hpmp_fetch Hcycle Hretire.
  assert (Hword : bv_extract 0 2 raw = Z_to_bv 2 3).
  { rewrite Hraw.
    rewrite <- (MemComposition.bv_extract_extract 0 2 0 7 32 _ ltac:(lia)).
    rewrite scalar_lr_d_opcode. apply bv_eq. reflexivity. }
  refine (scalar_sail_board_paged_lr_w8_cached_macro_from_fetch ram_size sys h s step_no
     raw aq rl rd rs1 tlb' ic fetch_bus e Hsize Hboundary HS Hwait Hnone Hprofile Hsatp
     Hstatus Hpmm Hlegal Hactive Hcanonical Hlookup Hperm Halign_va Hrange Hpmp
     _ _ Hcycle Hretire).
  - intros sampled Hsample Hcache Hcontrols _.
    destruct (scalar_sail_board_paged_fetch32_from_source ram_size 0 h sampled rom ram
      fetch_pa tlb' walk Hsize Hsample Hcache Hprofile Hsatp Hcontrols Hlegal Hactive_fetch
      Halign_fetch Hword Htrans Hwalk Hrange_fetch Hpmp_fetch)
      as (Hsource & Hbus & fetched & tf & Hfetch & _ & Hcache' & Hframe).
    change (fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (decode32 raw) tlb' ic)) in Hsource.
    assert (Hdecode : decode32 raw = Some source_insn).
    { rewrite Hraw. apply scalar_lr_d_decode. }
    rewrite Hdecode in Hsource.
    split; [exact Hsource|]. split; [exact Hbus|].
    destruct (SailPostlude.sail_return_runs reject_effects fetched sail_insn) as [td Hdecode_sail].
    exists fetched, tf, td.
    split; [exact Hfetch|]. split; [exact Hcache'|]. split; [exact Hframe|].
    rewrite Hraw, sail_decode_lr_d_symbolic. exact Hdecode_sail.
  - unfold fetch_bus. repeat rewrite Forall_app. repeat split;
      try (constructor; [apply scalar_ram_read_txn_success|constructor]).
    eapply scalar_direct_success_translation_load_store_trace. eassumption.
Qed.
