(** * Encoded AMO.W/D realized from a source direct translation *)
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
  ScalarAccessBoardPagedLrPrepared ScalarAccessBoardPagedFetchFromSource
  ScalarAccessAtomicSourceTranslation ScalarAccessBoardSourceWalk
  ScalarAccessTranslatedAlignment AmoEquiv_Op AmoEquivRam
  ScalarAccessAmoEncoding ScalarAccessAmoSailDecode ScalarAccessBoardPagedAmoExecute
  ScalarAccessBoardBareAmoEncoded ScalarAccessBoardPagedAmoWordExecute ScalarAccessBootPma XRegBridge
  ScalarAccessBoardRamPma Sv39EquivAtomicPermission Sv39EquivWalkBody PmpEquiv.
From Stdlib Require Import Logic.FunctionalExtensionality.
From RocqVM.ISA Require Import IntArith.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_paged_amo_positive_width aw :
  0 < width_bytes_Z (atomic_width_to_access aw).
Proof. destruct aw; vm_compute; reflexivity. Qed.

Local Lemma scalar_paged_amo_ram_width aw :
  (atomic_width_to_access aw = W4 /\ aw = AW4) \/
  (atomic_width_to_access aw = W8 /\ aw = AW8).
Proof. destruct aw; [left|right]; split; reflexivity. Qed.

Theorem scalar_sail_board_paged_amo_encoded_macro `{FloatOps} ram_size sys h s step_no
    (aw : AtomicWidth) (op : AmoOp) (aq rl : bool) rd rs1 rs2 fetch_pa tlb' walk pa tlb_data data_walk :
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
  let w := atomic_width_to_access aw in
  let source_insn := I_AMO aw op aq rl rd rs1 rs2 in
  let sail_insn := ST.AMO (sail_amoop_of_vm op, aq, rl, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w, ST.Regidx rd) in
  let eff := effective_priv cs priv AccAMO in
  let va := read_xreg h rs1 in
  let old := sail_amo_old_word ram pa w in
  let value := vm_amo_return aw old in
  let data := read_xreg h rs2 in
  let ram_final := mem_write_bytes ram pa (word_to_le_bytes w (eval_amo aw op old data)) in
  let mem_final := mkSailPhysicalMemory rom ram_final in
  let transaction := (BusAMO pa w op data, BusOk old) in
  let data_bus := data_walk ++ [transaction] in
  let txns := fetch_bus ++ data_bus in
  let h_fetch := set_icache (set_tlb h tlb') ic in
  let h_read := set_icache (set_tlb h tlb_data) ic in
  let h_reserved := set_reservation h_read (hart_reservation h) in
  let h_write := write_xreg h_reserved rd value in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram_final) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  R_sail_reservation (hart_reservation h) s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb' priv AccAMO va data_walk (TransOk pa tlb_data) ->
  bus_txns_step bus data_walk ram ram ->
  is_aligned va w = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccAMO) pa w AccAMO = true ->
  translation_active cs priv = true ->
  Z.rem (bv_unsigned (hart_pc h)) 4 = 0 ->
  raw = scalar_amo_word aw op aq rl rs1 rs2 rd ->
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
      (mkHartMacroObservation HRetired txns) h_final ram_final /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem_final trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final /\
    R_sail_reservation (hart_reservation h_final) final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv raw hi ic fetch_bus
    w source_insn sail_insn eff va old value data ram_final mem_final transaction data_bus txns h_fetch h_read h_reserved h_write retired
    h_final sys_final Hsize Hboundary Hres HS Hwait Hnone Hprofile Hsatp Hstatus Hpmm
    Hlegal Hactive Hdata Hdata_walk Halign_va Hrange Hpmp
    Hactive_fetch Halign_fetch Hraw Htrans Hwalk Hrange_fetch Hpmp_fetch Hcycle Hretire.
  assert (Hword : bv_extract 0 2 raw = Z_to_bv 2 3).
  { rewrite Hraw.
    rewrite <- (MemComposition.bv_extract_extract 0 2 0 7 32 _ ltac:(lia)).
    rewrite scalar_amo_opcode. apply bv_eq. reflexivity. }
  assert (Halign : is_aligned pa w = true).
  { eapply translate_addr_direct_success_preserves_alignment; eassumption. }
  assert (Hpma : pma_check_access cfg pa w AccAMO false false = Some pma_ram_attrs).
  { pose proof Hrange as Hbounds. unfold range_contains in Hbounds.
    apply bool_decide_eq_true_1 in Hbounds as [Hlo Hhi].
    change (bv_unsigned pa + width_bytes_Z w <= 0x80000000 + ram_size) in Hhi.
    pose proof (scalar_paged_amo_positive_width aw) as Hwidth. fold w in Hwidth.
    assert (Hvalid : paddr_valid pa = true).
    { unfold paddr_valid. apply bool_decide_true.
      change (bv_unsigned pa < 72057594037927936). lia. }
    unfold pma_check_access, pma_check_range, cfg, board. rewrite Hvalid.
    rewrite (scalar_sail_board_ram_pma_lookup ram_size 0 pa (width_bytes_Z w)
      Hsize Hwidth Hlo Hhi).
    destruct aw; reflexivity. }
  assert (Hkeep : set_reservation h_read (hart_reservation h) = h_read).
  { unfold h_read. now destruct h. }
  eapply (scalar_sail_board_atomic_macro_from_fetch_and_data_translation
     ram_size sys h s step_no raw source_insn sail_insn rd value (hart_reservation h)
     tlb' tlb_data ic fetch_bus data_bus ram_final Hsize Hboundary HS Hwait Hnone);
    [ | | | | |exact Hcycle|exact Hretire].
  - intros sampled Hsample Hcache Hcontrols _.
    destruct (scalar_sail_board_paged_fetch32_from_source ram_size 0 h sampled rom ram
      fetch_pa tlb' walk Hsize Hsample Hcache Hprofile Hsatp Hcontrols Hlegal Hactive_fetch
      Halign_fetch Hword Htrans Hwalk Hrange_fetch Hpmp_fetch)
      as (Hsource & Hbus & fetched & tf & Hfetch & _ & Hcache' & Hframe).
    change (fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (decode32 raw) tlb' ic)) in Hsource.
    assert (Hdecode : decode32 raw = Some source_insn).
    { rewrite Hraw. apply scalar_amo_decode. }
    rewrite Hdecode in Hsource.
    split; [exact Hsource|]. split; [exact Hbus|].
    destruct (SailPostlude.sail_return_runs reject_effects fetched sail_insn) as [td Hdecode_sail].
    exists fetched, tf, td.
    split; [exact Hfetch|]. split; [exact Hcache'|]. split; [exact Hframe|].
    rewrite Hraw, sail_decode_amo_symbolic. destruct aw; exact Hdecode_sail.
  - intros body Hrelated Hcontrols Hcache Hres_reg.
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
      rom ram AccAMO (ST.Atomic (sail_amoop_of_vm op, aq, rl, ST.Data, ST.Data)) va data_walk pa tlb_data
      Hrelated Hcache Hpaging_body (Sv39AtomicPermAMO (sail_amoop_of_vm op) aq rl) (fun _ => Hukte) Hsse Hpbmte
      (scalar_sail_board_ram_pte_reads_paired ram_size 0 cs va body ram Hsize
        (R_hart_pmp _ _ Hrelated) Hlegal Hpma_table Hhtif) Hdata Hdata_walk)
      as (translated & ttranslation & Htranslation & _ & Hnew_hart & Hnew_cache & Hframe).
    destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
    assert (Hsame : R_sail_reservation (hart_reservation h) translated).
    { unfold R_sail_reservation in *. rewrite Hframe by discriminate.
      now rewrite Hres_reg. }
    assert (HPma_translated :
      ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated = sail_rva20s64_pma_regions)
      by now rewrite Hframe by discriminate.
    assert (HHtif_translated :
      ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None)
      by now rewrite Hframe by discriminate.
    destruct aw.
    + destruct (scalar_sail_execute_board_paged_amo_w ram_size h_fetch body translated rom ram
        op aq rl rs1 rs2 rd tlb_data pa ttranslation Hrelated Hnew_hart Hsize Hrange
        Halign_va Halign Hmpv Hmpp HSbody Hpmm_body Hpaging_body Htranslation Hlegal Hpmp
        HPma_translated HHtif_translated) as (trace & Hexecute & _).
      exists translated, trace. split; [exact Hnew_cache|]. split; [exact Hframe|].
      now rewrite (ScalarAccessBoardBareAmoEncoded.scalar_amo_keep_sail_reservation _ _ Hsame).
    + destruct (scalar_sail_execute_board_paged_amo_d ram_size h_fetch body translated rom ram
        op aq rl rs1 rs2 rd tlb_data pa ttranslation Hrelated Hnew_hart Hsize Hrange
        Halign_va Halign Hmpv Hmpp HSbody Hpmm_body Hpaging_body Htranslation Hlegal Hpmp
        HPma_translated HHtif_translated) as (trace & Hexecute & _).
      exists translated, trace. split; [exact Hnew_cache|]. split; [exact Hframe|].
      now rewrite (ScalarAccessBoardBareAmoEncoded.scalar_amo_keep_sail_reservation _ _ Hsame).
  - intros Hfetch_source Hsbuf.
    change (hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h
      (HRetired, HBus (fetch_bus ++ data_bus)) retired).
    unfold retired, h_write, h_reserved. rewrite Hkeep. unfold data_bus.
    exact (@StepUsing_AMO H translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h fetch_bus data_walk 4 raw tlb' ic
      aw op aq rl rd rs1 rs2 pa tlb_data pma_ram_attrs old Hwait Hnone Hfetch_source Hsbuf
      Halign_va Hdata Hpmp Hpma).
  - unfold data_bus. eapply bus_txns_step_append; [exact Hdata_walk|].
    exact (@BusTxns_Cons RamState bus (BusAMO pa w op data) (BusOk old)
      [] ram ram_final ram_final
      (Ram_AMO (vb_ram_base board) (vb_ram_size board) pa w op data ram aw Hrange (scalar_paged_amo_ram_width aw))
      (@BusTxns_Nil RamState bus ram_final)).
  - unfold txns, fetch_bus, data_bus. repeat rewrite Forall_app. repeat split;
      try (constructor; [eexists; reflexivity|constructor]).
    + eapply Forall_impl; [|eapply scalar_direct_success_translation_load_store_trace; exact Htrans].
      intros t Ht. exact (proj2 Ht).
    + eapply Forall_impl; [|eapply scalar_direct_success_translation_load_store_trace; exact Hdata].
      intros t Ht. exact (proj2 Ht).
Qed.

Definition scalar_sail_board_paged_amo_d_encoded_macro `{FloatOps} ram_size sys h s step_no
    op aq rl rd rs1 rs2 fetch_pa tlb walk pa tlb_data data_walk :=
  scalar_sail_board_paged_amo_encoded_macro ram_size sys h s step_no
    AW8 op aq rl rd rs1 rs2 fetch_pa tlb walk pa tlb_data data_walk.

Definition scalar_sail_board_paged_amo_w_encoded_macro `{FloatOps} ram_size sys h s step_no
    op aq rl rd rs1 rs2 fetch_pa tlb walk pa tlb_data data_walk :=
  scalar_sail_board_paged_amo_encoded_macro ram_size sys h s step_no
    AW4 op aq rl rd rs1 rs2 fetch_pa tlb walk pa tlb_data data_walk.
