(** * Clocked LR.D with a generated Sv39 TLB-hit data translation *)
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
  ScalarAccessBoardPagedLrPrepared ScalarAccessAtomicDirectTranslationCache
  AmoEquiv_Op ScalarAccessTranslatedAlignment ScalarAccessBoardRamPma Sv39EquivAtomicPermission Sv39EquivWalkBody PmpEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_paged_lr_w8_cached_macro_from_fetch `{FloatOps} ram_size sys h s step_no
    (raw : word32) (aq rl : bool) rd rs1 tlb' ic fetch_bus e :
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
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus fetch_bus ram ram /\
    exists fetched trace decode_trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace) ->
  Forall scalar_ram_load_store_success fetch_bus ->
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
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv source_insn sail_insn
    eff va pa value transaction txns h_read h_reserved h_write retired h_final sys_final
    Hsize Hboundary HS Hwait Hnone Hprofile Hsatp Hstatus Hpmm Hlegal Hactive
    Hcanonical Hlookup Hperm Halign_va Hrange Hpmp Hfetch Hsuccess Hcy Hir.
  assert (Hnonmachine : eff <> PrivM).
  { intros Heff. unfold translation_active in Hactive. now rewrite Heff in Hactive. }
  assert (Hpriv : sv39_permission_priv eff (pmp_sail_priv eff)).
  { destruct eff; [constructor | constructor | contradiction]. }
  assert (Hsource_translation : translate_addr_direct cfg cs tlb' priv AccLoad va []
    (TransOk pa tlb')).
  { eapply TransDirect_TlbHitOk; eassumption. }
  assert (Halign : is_aligned pa W8 = true).
  { unfold pa. now apply scalar_pte_compose_preserves_alignment. }
  pose proof (scalar_sail_board_lrsc_w8_pma ram_size pa false Hsize Hrange) as Hpma.
  eapply (scalar_sail_board_atomic_macro_from_fetch ram_size sys h s step_no
    raw source_insn sail_insn rd value (Some pa) tlb' ic fetch_bus [transaction] ram
    Hsize Hboundary HS Hwait Hnone Hfetch); [ | | | |exact Hcy|exact Hir].
  - intros body Hrelated Hcontrols Hcache _.
    pose proof (scalar_paging_registers_from_hart h_read body eff Hrelated Hprofile Hsatp)
      as Hpaging_body.
    destruct (scalar_board_sv39_controls_frame s body Hcontrols
      (scalar_boundary_controls _ _ _ Hboundary)) as [Hpma_table Hhtif Hukte Hsse Hpbmte].
    pose proof (Hpaging_body Hnonmachine) as (_ & HSbody & Hsxl & _).
    assert (Hpmm_body : scalar_pmm_disabled body eff).
    { eapply scalar_board_controls_frame_pmm; eassumption. }
    destruct (scalar_sv39_cached_atomic_from_direct_translation_cache board cfg h_read body
      rom ram AccLoad va (ST.LoadReserved (aq, rl, ST.Data)) (pmp_sail_priv eff) e
      Hrelated Hcache Hactive Hcanonical Hpriv (Sv39AtomicPermLR aq rl)
      HSbody Hsxl (fun _ => Hukte) Hsse Hpbmte Hlookup Hperm)
      as (_ & _ & ttranslation & Htranslation & _).
    destruct (sail_board_lr_checked_read_w8_from_profile ram_size cs body rom ram pa eff aq rl
      Hsize Hrange Halign (R_hart_pmp _ _ Hrelated) Hlegal Hpmp Hpma_table Hhtif)
      as [tread Hchecked].
    assert (Hvalid : paddr_valid pa = true).
    { unfold range_contains in Hrange. apply bool_decide_eq_true_1 in Hrange as [Hlo Hhi].
      unfold paddr_valid. apply bool_decide_true.
      change (bv_unsigned pa < 72057594037927936).
      change (bv_unsigned pa + 8 <= 0x80000000 + ram_size) in Hhi. lia. }
    destruct (sail_aligned_atomic_virtual_geometry va AW8 Halign_va) as [Halign_virt Hsplit].
    assert (Hoffset : bv_add (read_xreg h_read rs1) (sext64 (Z_to_bv 12 0)) = va).
    { change (@add_vec_int 64 va 0 = va). apply ScalarAccessVirtualRead.add_addr_zero. }
    destruct (scalar_sail_board_paged_lr_execute_loadres_w8_prepared board h_read body mem
      va pa aq rl rs1 rd ttranslation tread Hrelated Hpaging_body Hstatus HSbody Hpmm_body
      Hactive eq_refl Hoffset Hvalid Halign ltac:(intros T err [regs memory]; reflexivity)
      Htranslation Hchecked Halign_virt Hsplit) as [trace Hexecute].
    exists trace. rewrite sail_sext64_identity in Hexecute.
    exact Hexecute.
  - intros Hsource_fetch Hbuffer.
    replace (fetch_bus ++ [transaction]) with (fetch_bus ++ [] ++ [transaction]) by reflexivity.
    exact (@StepUsing_LR H translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h fetch_bus [] 4 raw tlb' ic
      AW8 aq rl rd rs1 pa tlb' pma_ram_attrs value Hwait Hnone Hsource_fetch Hbuffer
      Halign_va Hsource_translation Hpmp Hpma).
  - unfold transaction. econstructor; [|constructor].
    unfold value, scalar_sail_lr_ram_read_value. now apply Ram_Load.
  - apply Forall_app. split; [exact Hsuccess|].
    constructor; [split; [exact I|eexists; reflexivity]|constructor].
Qed.
