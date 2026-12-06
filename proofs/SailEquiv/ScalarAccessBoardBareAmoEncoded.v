(** * Encoded Bare AMO.W/D retirement for all nine read-modify-write operations *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From Stdlib Require Import Logic.FunctionalExtensionality.
From RocqVM.ISA Require Import IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  BareFetch RamChunks HartStateEquiv MachineRegisterEquiv ClockBridge XRegBridge LrScEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessBoardBoundary
  ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessBoardScalarSetup
  ScalarAccessBoardBareFetch ScalarAccessPointerMask ScalarPagingProfilePreservation
  ScalarAccessPaging SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan
  MemComposition ScalarAccessSourceRamTrace ScalarAccessDirectTranslationCache
  ScalarAccessBoardLrReservationState ScalarAccessBoardRamPma
  AmoEquivRam AmoEquiv_Op ScalarAccessBoardAmoMacro ScalarAccessAmoEncoding ScalarAccessAmoSailDecode
  ScalarAccessBoardBareAmoExecute ScalarAccessBoardBareAmoWordExecute.
From RocqVMProofs.SailEquiv Require PmpEquiv SailPostlude.
Import ListNotations.
Open Scope Z_scope.


Local Lemma scalar_amo_keep_sail_reservation s r :
  R_sail_reservation r s -> scalar_sail_set_reservation s r = s.
Proof.
  unfold R_sail_reservation, scalar_sail_set_reservation, sail_reservation_addr_reg.
  intro H. rewrite <- H. destruct s.
  unfold PmpEquiv.ST.register_set, LrScEquiv.ST.register_lookup. cbn beta iota zeta.
  f_equal. apply functional_extensionality. intros reg.
  destruct reg; reflexivity.
Qed.

Local Lemma scalar_amo_positive_width aw :
  0 < width_bytes_Z (atomic_width_to_access aw).
Proof. destruct aw; vm_compute; reflexivity. Qed.

Theorem scalar_sail_board_bare_amo_encoded_macro `{FloatOps} ram_size sys h s step_no
    (aw : AtomicWidth) (op : AmoOp) (aq rl : bool) rd rs1 rs2 :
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
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let raw := ram_word32 ram pc in
  let tlb' := hart_tlb h in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pc (ram_half ram pc))
    hi (ram_half ram hi) in
  let fetch_bus := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (hi, W2)] in
  let w := atomic_width_to_access aw in
  let source_insn := I_AMO aw op aq rl rd rs1 rs2 in
  let sail_insn := ST.AMO (sail_amoop_of_vm op, aq, rl, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w, ST.Regidx rd) in
  let eff := effective_priv cs priv AccAMO in
  let pa := read_xreg h rs1 in
  let old := sail_amo_old_word ram pa w in
  let value := vm_amo_return aw old in
  let data := read_xreg h rs2 in
  let ram_final := mem_write_bytes ram pa (word_to_le_bytes w (eval_amo aw op old data)) in
  let mem_final := mkSailPhysicalMemory rom ram_final in
  let transaction := (BusAMO pa w op data, BusOk old) in
  let txns := fetch_bus ++ [transaction] in
  let h_read := set_icache (set_tlb h tlb') ic in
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
  translation_active cs eff = false ->
  is_aligned pa w = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  pmp_check (csr_pmp cs) eff pa w AccAMO = true ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  translation_active cs priv = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  raw = scalar_amo_word aw op aq rl rs1 rs2 rd ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp cs) priv pc W4 AccFetch = true ->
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
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv pc hi raw tlb' ic fetch_bus
    w source_insn sail_insn eff pa old value data ram_final mem_final transaction txns h_read h_reserved
    h_write retired h_final sys_final Hsize Hboundary Hres HS Hwait Hnone Hbare Halign Hrange
    Hpmp Hprofile Hsatp Hstatus Hpmm Hlegal Hbare_fetch Halign_fetch Hraw Hrange_fetch
    Hpmp_fetch Hcycle Hretire.
  assert (Hpma : pma_check_access cfg pa w AccAMO false false = Some pma_ram_attrs).
  { pose proof Hrange as Hbounds. unfold range_contains in Hbounds.
    apply bool_decide_eq_true_1 in Hbounds as [Hlo Hhi].
    change (bv_unsigned pa + width_bytes_Z w <= 0x80000000 + ram_size) in Hhi.
    pose proof (scalar_amo_positive_width aw) as Hwidth. fold w in Hwidth.
    assert (Hvalid : paddr_valid pa = true).
    { unfold paddr_valid. apply bool_decide_true.
      change (bv_unsigned pa < 72057594037927936).
      lia. }
    unfold pma_check_access, pma_check_range, cfg, board. rewrite Hvalid.
    rewrite (scalar_sail_board_ram_pma_lookup ram_size 0 pa (width_bytes_Z w)
      Hsize Hwidth Hlo Hhi).
    destruct aw; reflexivity. }
  assert (Hword : bv_extract 0 2 raw = Z_to_bv 2 3).
  { rewrite Hraw.
    rewrite <- (MemComposition.bv_extract_extract 0 2 0 7 32 _ ltac:(lia)).
    rewrite scalar_amo_opcode. apply bv_eq. reflexivity. }
  refine (scalar_sail_board_amo_macro_from_fetch ram_size sys h s step_no raw aw op aq rl
    rd rs1 rs2 tlb' ic fetch_bus Hsize Hboundary HS Hwait Hnone Hbare Halign Hrange Hpmp Hpma
    _ _ _ Hcycle Hretire).
  - intros sampled Hsample Hcache Hcontrols _.
    destruct Hcontrols as [Hpma_table Hhtif _ _ _].
    destruct (scalar_sail_board_bare_fetch32 ram_size 0 h sampled rom ram Hsize Hsample
      (scalar_paging_registers_from_hart h sampled (hart_priv h) Hsample Hprofile Hsatp)
      Hbare_fetch Halign_fetch Hword Hrange_fetch Hpmp_fetch Hlegal Hpma_table Hhtif)
      as (Hsource & Hbus & tf & Hfetch).
    change (fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (decode32 raw) tlb' ic)) in Hsource.
    assert (Hdecode : decode32 raw = Some source_insn).
    { rewrite Hraw. apply scalar_amo_decode. }
    rewrite Hdecode in Hsource.
    split; [exact Hsource|]. split; [exact Hbus|].
    destruct (SailPostlude.sail_return_runs reject_effects sampled sail_insn) as [td Hdecode_sail].
    exists sampled, tf, td.
    split; [exact Hfetch|]. split; [exact Hcache|]. split; [intros; reflexivity|].
    rewrite Hraw, sail_decode_amo_symbolic. destruct aw; exact Hdecode_sail.
  - intros body Hrelated Hcontrols Hres_reg.
    pose proof (scalar_paging_registers_from_hart h_read body eff Hrelated Hprofile Hsatp)
      as Hpaging_body.
    assert (Hpmm_body : scalar_pmm_disabled body eff).
    { eapply scalar_board_controls_frame_pmm; eassumption. }
    assert (HSbody : @eq_vec 1
        (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
    { assert (Hsame : ST.register_lookup sail_r_misa body =
          ST.register_lookup sail_r_misa s).
      { transitivity (csr_misa (hart_csr h)).
        - exact (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hrelated)).
        - symmetry. exact (R_mc_misa _ _ (R_hart_machine_csrs _ _
            (scalar_boundary_hart_related _ _ _ Hboundary))). }
      now rewrite Hsame. }
    destruct (scalar_board_sv39_controls_frame s body Hcontrols
      (scalar_boundary_controls _ _ _ Hboundary)) as [Hpma_table Hhtif _ _ _].
    destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
    assert (Hsame : R_sail_reservation (hart_reservation h) body).
    { unfold R_sail_reservation in *. now rewrite Hres_reg. }
    rewrite (scalar_amo_keep_sail_reservation _ _ Hsame).
    destruct aw.
    + destruct (scalar_sail_execute_board_bare_amo_w ram_size h_read body rom ram op aq rl rs1 rs2 rd
        Hrelated Hsize Hrange Halign Hmpv Hmpp HSbody Hpmm_body Hpaging_body Hbare Hlegal
        Hpmp Hpma_table Hhtif) as (trace & Hexecute & _).
      now exists trace.
    + destruct (scalar_sail_execute_board_bare_amo_d ram_size h_read body rom ram op aq rl rs1 rs2 rd
        Hrelated Hsize Hrange Halign Hmpv Hmpp HSbody Hpmm_body Hpaging_body Hbare Hlegal
        Hpmp Hpma_table Hhtif) as (trace & Hexecute & _).
      now exists trace.
  - unfold fetch_bus. repeat first [apply scalar_ram_read_txn_success | constructor].
Qed.

Definition scalar_sail_board_bare_amo_d_encoded_macro `{FloatOps} ram_size sys h s step_no
    op aq rl rd rs1 rs2 :=
  scalar_sail_board_bare_amo_encoded_macro ram_size sys h s step_no AW8 op aq rl rd rs1 rs2.

Definition scalar_sail_board_bare_amo_w_encoded_macro `{FloatOps} ram_size sys h s step_no
    op aq rl rd rs1 rs2 :=
  scalar_sail_board_bare_amo_encoded_macro ram_size sys h s step_no AW4 op aq rl rd rs1 rs2.
