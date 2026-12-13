(** * Encoded LR.W realized from a source direct translation *)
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
  ScalarAccessBoardBareFetch ScalarAccessBoardLrMacro ScalarAccessLrWordEncoding ScalarAccessLrWordSailDecode
  ScalarAccessBoardAtomicRamPolicy ScalarAccessBoardAtomicGeometry
  ScalarAccessPointerMask ScalarPagingProfilePreservation ScalarAccessPaging SatpModePreservation
  ScalarMstatusModePreservation Sv39EquivPmpScan LrScEquiv MemComposition
  ScalarAccessSourceRamTrace ScalarAccessVirtualRead ScalarAccessDirectTranslationCache FenceEquiv
  ScalarAccessBoardLrCheckedReadW4 ScalarAccessBoardLrReservationState ScalarAccessBoardControls
  ScalarAccessBoardPagedLrWordBody ScalarAccessBoardPagedFetchFromSource
  ScalarAccessAtomicSourceTranslation ScalarAccessBoardSourceWalk
  ScalarAccessTranslatedAlignment
  ScalarAccessBoardRamPma Sv39EquivAtomicPermission Sv39EquivWalkBody PmpEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

(** The same direct-translation premise admits a cache hit or a successful
    walk. [data_walk] records its exact source bus transactions. *)
Theorem scalar_sail_board_paged_lr_w4_direct_encoded_macro `{FloatOps} ram_size sys h s step_no
    (aq rl : bool) rd rs1 fetch_pa tlb' walk pa tlb_data data_walk :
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
  let source_insn := I_LR AW4 aq rl rd rs1 in
  let sail_insn := ST.LOADRES (aq, rl, ST.Regidx rs1, 4, ST.Regidx rd) in
  let eff := effective_priv cs priv AccLoad in
  let va := read_xreg h rs1 in
  let rdata := sail_lr_load_value ram pa W4 in
  let value := vm_lr_return AW4 rdata in
  let transaction := (BusLoad pa W4 RData, BusOk rdata) in
  let data_bus := data_walk ++ [transaction] in
  let txns := fetch_bus ++ data_bus in
  let h_fetch := set_icache (set_tlb h tlb') ic in
  let h_read := set_icache (set_tlb h tlb_data) ic in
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
  translate_addr_direct cfg cs tlb' priv AccLoad va data_walk (TransOk pa tlb_data) ->
  bus_txns_step bus data_walk ram ram ->
  is_aligned va W4 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W4 = true ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa W4 AccLoad = true ->
  translation_active cs priv = true ->
  Z.rem (bv_unsigned (hart_pc h)) 4 = 0 ->
  raw = scalar_lr_w_word aq rl rs1 rd ->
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
    source_insn sail_insn eff va rdata value transaction data_bus txns h_fetch h_read h_reserved h_write retired
    h_final sys_final Hsize Hboundary HS Hwait Hnone Hprofile Hsatp Hstatus Hpmm
    Hlegal Hactive Hdata Hdata_walk Halign_va Hrange Hpmp
    Hactive_fetch Halign_fetch Hraw Htrans Hwalk Hrange_fetch Hpmp_fetch Hcycle Hretire.
  assert (Hword : bv_extract 0 2 raw = Z_to_bv 2 3).
  { rewrite Hraw.
    rewrite <- (MemComposition.bv_extract_extract 0 2 0 7 32 _ ltac:(lia)).
    rewrite scalar_lr_w_opcode. apply bv_eq. reflexivity. }
  assert (Halign : is_aligned pa W4 = true).
  { eapply translate_addr_direct_success_preserves_alignment; eassumption. }
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\
      bv_unsigned pa + 4 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). lia. }
  assert (Hpma : pma_check_access cfg pa W4 AccLoad true false = Some pma_ram_attrs).
  { unfold pma_check_access, pma_check_range. rewrite Hvalid.
    unfold cfg, board. change (width_bytes_Z W4) with 4.
    rewrite (scalar_sail_board_ram_pma_lookup ram_size 0 pa 4
      ltac:(lia) ltac:(lia) Hlo Hhi). reflexivity. }
  eapply (scalar_sail_board_atomic_macro_from_fetch_and_data_translation
     ram_size sys h s step_no raw source_insn sail_insn rd value (Some pa)
     tlb' tlb_data ic fetch_bus data_bus ram Hsize Hboundary HS Hwait Hnone);
    [ | | | | |exact Hcycle|exact Hretire].
  - intros sampled Hsample Hcache Hcontrols _.
    destruct (scalar_sail_board_paged_fetch32_from_source ram_size 0 h sampled rom ram
      fetch_pa tlb' walk Hsize Hsample Hcache Hprofile Hsatp Hcontrols Hlegal Hactive_fetch
      Halign_fetch Hword Htrans Hwalk Hrange_fetch Hpmp_fetch)
      as (Hsource & Hbus & fetched & tf & Hfetch & _ & Hcache' & Hframe).
    change (fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (decode32 raw) tlb' ic)) in Hsource.
    assert (Hdecode : decode32 raw = Some source_insn).
    { rewrite Hraw. apply scalar_lr_w_decode. }
    rewrite Hdecode in Hsource.
    split; [exact Hsource|]. split; [exact Hbus|].
    destruct (SailPostlude.sail_return_runs reject_effects fetched sail_insn) as [td Hdecode_sail].
    exists fetched, tf, td.
    split; [exact Hfetch|]. split; [exact Hcache'|]. split; [exact Hframe|].
    rewrite Hraw, sail_decode_lr_w_symbolic. exact Hdecode_sail.
  - intros body Hrelated Hcontrols Hcache _.
    pose proof (scalar_paging_registers_from_hart h_fetch body eff Hrelated Hprofile Hsatp)
      as Hpaging_body.
    destruct (scalar_board_sv39_controls_frame s body Hcontrols
      (scalar_boundary_controls _ _ _ Hboundary)) as [Hpma_table Hhtif Hukte Hsse Hpbmte].
    assert (Hnonmachine : eff <> PrivM).
    { intros Heff. unfold translation_active in Hactive. now rewrite Heff in Hactive. }
    pose proof (Hpaging_body Hnonmachine) as (_ & HSbody & _ & _).
    assert (Hpmm_body : scalar_pmm_disabled body eff).
    { eapply scalar_board_controls_frame_pmm; eassumption. }
    destruct (scalar_source_atomic_direct_translation_runs_sail_with_trace board cfg h_fetch body
      rom ram AccLoad (ST.LoadReserved (aq, rl, ST.Data)) va data_walk pa tlb_data
      Hrelated Hcache Hpaging_body (Sv39AtomicPermLR aq rl) (fun _ => Hukte) Hsse Hpbmte
      (scalar_sail_board_ram_pte_reads_paired ram_size 0 cs va body ram Hsize
        (R_hart_pmp _ _ Hrelated) Hlegal Hpma_table Hhtif) Hdata Hdata_walk)
      as (translated & ttranslation & Htranslation & _ & _ & Hnew_cache & Hframe).
    pose proof (R_hart_frame_tlb _ _ _ Hrelated Hframe) as Hrelated_translated.
    destruct (sail_board_lr_checked_read_w4_from_profile ram_size cs translated rom ram pa eff aq rl
      Hsize Hrange Halign (R_hart_pmp _ _ Hrelated_translated) Hlegal Hpmp
      ltac:(now rewrite Hframe by discriminate) ltac:(now rewrite Hframe by discriminate))
      as [tread Hchecked].
    destruct (sail_aligned_atomic_virtual_geometry va AW4 Halign_va) as [Halign_virt Hsplit].
    assert (Hoffset : bv_add (read_xreg h_fetch rs1) (sext64 (Z_to_bv 12 0)) = va).
    { change (@add_vec_int 64 va 0 = va). apply ScalarAccessVirtualRead.add_addr_zero. }
    destruct (scalar_sail_board_paged_lr_execute_loadres_w4_after_translation
      board h_fetch body translated mem va pa aq rl rs1 rd ttranslation tread
      Hrelated Hrelated_translated Hpaging_body Hstatus HSbody Hpmm_body Hactive eq_refl Hoffset
      Hvalid Halign ltac:(intros T err [regs memory]; reflexivity) Htranslation Hchecked
      Halign_virt Hsplit) as [trace Hexecute].
    exists translated, trace. split; [exact Hnew_cache|]. split; [exact Hframe|].
    change (Sail.sign_extend' 64 (sail_lr_payload (sail_main_ram mem) pa W4))
      with (Sail.sign_extend' 64 (sail_lr_payload ram pa W4)) in Hexecute.
    rewrite sail_lr_return_agrees_aw4 in Hexecute. exact Hexecute.
  - intros Hfetch_source Hsbuf. unfold txns, data_bus.
    exact (@StepUsing_LR H translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h fetch_bus data_walk 4 raw tlb' ic
      AW4 aq rl rd rs1 pa tlb_data pma_ram_attrs rdata Hwait Hnone Hfetch_source Hsbuf
      Halign_va Hdata Hpmp Hpma).
  - unfold data_bus. eapply bus_txns_step_append; [exact Hdata_walk|].
    unfold transaction. econstructor; [|constructor].
    unfold rdata, sail_lr_load_value. now apply Ram_Load.
  - eapply Forall_impl with (P := scalar_ram_load_store_success).
    { intros t Ht. exact (proj2 Ht). }
    unfold txns, fetch_bus, data_bus. repeat rewrite Forall_app. repeat split;
      try (constructor; [apply scalar_ram_read_txn_success|constructor]).
    + eapply scalar_direct_success_translation_load_store_trace; eassumption.
    + eapply scalar_direct_success_translation_load_store_trace; eassumption.
    + constructor; [split; [exact I|eexists; reflexivity]|constructor].
Qed.
