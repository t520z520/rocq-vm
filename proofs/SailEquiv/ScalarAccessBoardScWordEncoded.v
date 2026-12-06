(** * Symbolic Bare SC.W retirement from the instruction word in RAM *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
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
  ScalarAccessBoardBareFetch ScalarAccessBoardLrMacro ScalarAccessScWordEncoding ScalarAccessScWordSailDecode
  ScalarAccessBoardBareLrPrepared ScalarAccessBoardAtomicRamPolicy ScalarAccessBoardAtomicGeometry
  ScalarAccessPointerMask ScalarPagingProfilePreservation ScalarAccessPaging SatpModePreservation
  ScalarMstatusModePreservation Sv39EquivPmpScan LrScEquiv MemComposition
  ScalarAccessSourceRamTrace ScalarAccessVirtualRead ScalarAccessDirectTranslationCache FenceEquiv
  ScalarAccessBoardScWordPrepared ScalarAccessBoardRamPma
  ScalarAccessBoardLrReservationState XRegBridge.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

(** This produces exactly the fetch/decode premise consumed by
    [the clocked SC.W board macros]. The execution of STORECON
    remains a separate prepared premise of that macro. *)
Theorem scalar_sail_board_bare_sc_word_encoded_fetch ram_size h s rom ram (aq rl : bool) (rs1 rs2 rd : reg_id) :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let pc := hart_pc h in
  let raw := ram_word32 ram pc in
  let hi := bv_add_Z pc 2 in
  let tlb' := hart_tlb h in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pc (ram_half ram pc))
    hi (ram_half ram hi) in
  let fetch_bus := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (hi, W2)] in
  let source_insn := I_SC AW4 aq rl rd rs1 rs2 in
  let sail_insn := ST.STORECON
    (aq, rl, ST.Regidx rs2, ST.Regidx rs1, 4, ST.Regidx rd) in
  4 <= ram_size <= 0x80000000 ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  translation_active (hart_csr h) (hart_priv h) = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  raw = scalar_sc_w_word aq rl rs1 rs2 rd ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp (hart_csr h)) (hart_priv h) pc W4 AccFetch = true ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h fetch_bus
      (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      fetch_bus ram ram /\
    exists fetched trace decode_trace,
      sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
        (sampled, mkSailPhysicalMemory rom ram) (ST.F_Base raw)
        (fetched, mkSailPhysicalMemory rom ram) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg ->
        ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace.
Proof.
  intros board cfg pc raw hi tlb' ic fetch_bus source_insn sail_insn
    Hsize Hprofile Hsatp Hbare Halign Hraw Hrange Hpmp Hlegal.
  intros sampled Hsample Hcache Hcontrols Hmisa.
  assert (Hword : bv_extract 0 2 raw = Z_to_bv 2 3).
  { rewrite Hraw.
    rewrite <- (MemComposition.bv_extract_extract 0 2 0 7 32 _ ltac:(lia)).
    rewrite scalar_sc_w_opcode. apply bv_eq. reflexivity. }
  destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmte].
  destruct (scalar_sail_board_bare_fetch32 ram_size 0 h sampled rom ram
      ltac:(lia) Hsample
      (scalar_paging_registers_from_hart h sampled (hart_priv h)
        Hsample Hprofile Hsatp)
      Hbare Halign Hword Hrange Hpmp Hlegal Hpma Hhtif)
    as (Hsource_fetch & Hfetch_bus & tf & Hfetch).
  change (fetch_instr_direct cfg h fetch_bus
    (FetchOk 4 raw (decode32 raw) tlb' ic)) in Hsource_fetch.
  assert (Hsource_decode : decode32 raw = Some source_insn).
  { rewrite Hraw. apply scalar_sc_w_decode. }
  rewrite Hsource_decode in Hsource_fetch.
  split; [exact Hsource_fetch|]. split; [exact Hfetch_bus|].
  exists sampled, tf.
  destruct (SailPostlude.sail_return_runs reject_effects sampled sail_insn) as (td & Hdecode).
  exists td.
  split; [exact Hfetch|]. split; [exact Hcache|]. split.
  - intros r _. reflexivity.
  - rewrite Hraw, sail_decode_sc_w_symbolic.
    exact Hdecode.
Qed.

Theorem scalar_sail_board_bare_sc_word_encoded_macro `{FloatOps} ram_size sys h s step_no
    (aq rl : bool) (rs1 rs2 rd : reg_id) :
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
  let eff := effective_priv cs priv AccStore in
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let pa := read_xreg h rs1 in
  let matched := reservation_matches cfg (hart_reservation h) pa in
  let value := sail_sc_result_value matched in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pc (ram_half ram pc))
    hi (ram_half ram hi) in
  let fetch_bus := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (hi, W2)] in
  let payload := read_xreg h rs2 in
  let txn := (BusStore pa W4 payload, BusOk (Z_to_bv 64 0)) in
  let txns := fetch_bus ++ (if matched then [txn] else []) in
  let ram_final := if matched then mem_write_bytes ram pa (word_to_le_bytes W4 payload) else ram in
  let mem_final := mkSailPhysicalMemory rom ram_final in
  let h_read := set_icache (set_tlb h (hart_tlb h)) ic in
  let next := set_sbuf (retire_to (write_xreg (set_reservation h_read None) rd value)
    (bv_add_Z pc 4)) [] in
  let sys' := scalar_source_board_tick (scalar_source_board next sys ram_final) in
  4 <= ram_size <= 0x80000000 ->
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
  translation_active cs priv = false ->
  translation_active cs eff = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  ram_word32 ram pc = scalar_sc_w_word aq rl rs1 rs2 rd ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp cs) priv pc W4 AccFetch = true ->
  is_aligned pa W4 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W4 = true ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) next ram_final /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem_final trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys' next final /\
    R_scalar_board_boundary sys' next final /\
    R_sail_reservation (hart_reservation next) final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv eff pc hi pa matched
    value ic fetch_bus payload txn txns ram_final mem_final h_read next sys'
    Hsize Hboundary Hres HS Hwait Hnone Hprofile Hsatp Hstatus Hpmm
    Hlegal Hbare_fetch Hbare_store Halign_pc Hraw Hrange_pc Hpmp_pc Halign Hrange Hpmp Hcy Hir.
  pose proof (scalar_sail_board_bare_sc_word_encoded_fetch ram_size h s rom ram aq rl rs1 rs2 rd
    Hsize Hprofile Hsatp Hbare_fetch Halign_pc Hraw Hrange_pc Hpmp_pc Hlegal) as Hfetch.
  assert (Hfetch_success : Forall scalar_ram_load_store_success fetch_bus).
  { unfold fetch_bus. apply Forall_cons.
    - split; [exact I | eexists; reflexivity].
    - apply Forall_cons.
      + split; [exact I | eexists; reflexivity].
      + constructor. }
  assert (Hexec : forall body, R_hart h_read body -> scalar_board_controls_preserved s body ->
    ST.register_lookup sail_reservation_addr_reg body = ST.register_lookup sail_reservation_addr_reg s ->
    exists trace, sail_run handle
      (Sail.execute (ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1, 4, ST.Regidx rd)))
      (body, mem) Sail.RETIRE_SUCCESS
      (sail_xwrite (scalar_sail_set_reservation body None) rd value, mem_final) trace).
  { intros body Hrelated Hcontrols Hres_reg.
    assert (Hpaging_body : scalar_paging_registers cs eff body).
    { exact (scalar_paging_registers_from_hart h_read body eff Hrelated Hprofile Hsatp). }
    assert (HSbody : @eq_vec 1
        (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
    { assert (Hsame : ST.register_lookup sail_r_misa body =
          ST.register_lookup sail_r_misa s).
      { transitivity (csr_misa (hart_csr h)).
        - exact (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hrelated)).
        - symmetry. exact (R_mc_misa _ _ (R_hart_machine_csrs _ _
            (scalar_boundary_hart_related _ _ _ Hboundary))). }
      now rewrite Hsame. }
    assert (Hpmm_body : scalar_pmm_disabled body eff).
    { eapply scalar_board_controls_frame_pmm; eassumption. }
    pose proof (scalar_board_sv39_controls_frame s body Hcontrols
      (scalar_boundary_controls _ _ _ Hboundary)) as Hbody_controls.
    assert (Hres_body : R_sail_reservation (hart_reservation h_read) body).
    { unfold R_sail_reservation in *. rewrite Hres_reg. exact Hres. }
    destruct (sail_board_bare_sc_exec_w4_from_profile ram_size h_read body rom ram aq rl rs1 rs2 rd
      ltac:(lia) Hrelated Hres_body Hpaging_body Hstatus HSbody Hpmm_body Hbare_store
      Halign Hrange Hlegal Hpmp (scalar_board_sv39_pma _ Hbody_controls)
      (scalar_board_sv39_htif _ Hbody_controls)) as [trace Hrun].
    exists trace. exact Hrun. }
  set (source_insn := I_SC AW4 aq rl rd rs1 rs2).
  set (sail_insn := ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1, 4, ST.Regidx rd)).
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). lia. }
  assert (Hpma : pma_check_access cfg pa W4 AccStore true false = Some pma_ram_attrs).
  { unfold pma_check_access, pma_check_range. rewrite Hvalid.
    unfold cfg, board. change (width_bytes_Z W4) with 4.
    rewrite (scalar_sail_board_ram_pma_lookup ram_size 0 pa 4
      ltac:(lia) ltac:(lia) Hlo Hhi). reflexivity. }
  unfold matched in *. destruct (reservation_matches cfg (hart_reservation h) pa) eqn:Hmatch.
  - eapply (scalar_sail_board_atomic_macro_from_fetch ram_size sys h s step_no
     (ram_word32 ram pc) source_insn sail_insn rd value None (hart_tlb h) ic
     fetch_bus [txn] ram_final ltac:(lia) Hboundary HS Hwait Hnone Hfetch (fun body Hb Hc _ Hr => Hexec body Hb Hc Hr));
      [ | | |exact Hcy|exact Hir].
    + intros Hfetch_source Hbuffer.
      replace (fetch_bus ++ [txn]) with (fetch_bus ++ [] ++ [txn]) by reflexivity.
      exact (@StepUsing_SC_Success H translate_addr_direct (HartOutcome * HartEvent)%type
        (fun outcome event => (outcome, event)) cfg irqs mtime h fetch_bus [] 4 (ram_word32 ram pc)
        (hart_tlb h) ic AW4 aq rl rd rs1 rs2 pa (hart_tlb h) pma_ram_attrs (Z_to_bv 64 0)
        Hwait Hnone Hfetch_source Hbuffer Halign
        (TransDirect_Bare cfg cs (hart_tlb h) priv AccStore pa Hbare_store) Hpmp Hpma Hmatch).
    + unfold txn, ram_final. econstructor; [now apply Ram_Store | constructor].
    + apply Forall_app. split; [exact Hfetch_success |].
      constructor; [split; [exact I | eexists; reflexivity] | constructor].
  - eapply (scalar_sail_board_atomic_macro_from_fetch ram_size sys h s step_no
     (ram_word32 ram pc) source_insn sail_insn rd value None (hart_tlb h) ic
     fetch_bus [] ram ltac:(lia) Hboundary HS Hwait Hnone Hfetch (fun body Hb Hc _ Hr => Hexec body Hb Hc Hr));
      [ |constructor| |exact Hcy|exact Hir].
    + intros Hfetch_source Hbuffer.
      exact (@StepUsing_SC_Fail H translate_addr_direct (HartOutcome * HartEvent)%type
        (fun outcome event => (outcome, event)) cfg irqs mtime h fetch_bus [] 4 (ram_word32 ram pc)
        (hart_tlb h) ic AW4 aq rl rd rs1 rs2 pa (hart_tlb h) pma_ram_attrs
        Hwait Hnone Hfetch_source Hbuffer Halign
        (TransDirect_Bare cfg cs (hart_tlb h) priv AccStore pa Hbare_store) Hpmp Hpma (or_intror Hmatch)).
    + now rewrite app_nil_r.
Qed.
