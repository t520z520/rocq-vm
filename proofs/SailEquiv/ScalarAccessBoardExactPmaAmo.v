(** * Exact-PMA AMO execution in the translated RAM range *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart IntArith PMP Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv
  ScalarAccessLoadState XRegBridge IrqEquivTimerProfile ScalarAccessPaging
  ScalarAccessPointerMask ScalarAccessAddressing ScalarAccessPmaRangeComposition ScalarAccessBoardAtomicGeometry
  Sv39EquivPmpScan ScalarAccessBootPma AmoEquivRam ScalarAccessBoardAmoSetup
  ScalarAccessBoardAmoRamPolicy ScalarAccessBoardAmoRamExecute.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardPagedAmoExecute
  ScalarAccessBoardAmoWordRamPolicy ScalarAccessBoardAmoRamWordExecute AmoEquiv_Op.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SailMacro SeqMacroOutcome BoundaryOutcomeAgreement
  ClockBridge PCBridge IrqEquivUpdateFull ICacheBoundary RamChunks
  ScalarAccessAmoEncoding ScalarAccessAmoSailDecode ScalarAccessAtomicSourceTranslation
  Sv39EquivAtomicPermission ScalarAccessTranslatedAlignment ScalarAccessSourceTranslation
  ScalarAccessBoardExactPmaAtomicRam ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaAtomicRound ScalarAccessBoardClockSchedule ScalarAccessBoardAmoSourceRoute
  ScalarAccessSourceRamTrace ScalarAccessBoardRamPma
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessSourceBoardMacro
  ScalarAccessBoardBoundaryComposition ScalarMstatusModePreservation ScalarPagingProfilePreservation
  ScalarAccessBoardBareAmoEncoded LrScEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_execute_board_exact_amo
    ram_size h s translated rom ram aw op aq rl rs1 rs2 rd tlb' pa ttranslate :
  let board := sail_rva20s64_board_config ram_size in
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccAMO in
  let va := read_xreg h rs1 in
  let sop := sail_amoop_of_vm op in
  let h_translated := set_tlb h tlb' in
  let mem := mkSailPhysicalMemory rom ram in
  let w := atomic_width_to_access aw in
  let old := sail_amo_old_word ram pa w in
  let ret := vm_amo_return aw old in
  let body := sail_xwrite translated rd ret in
  let new := eval_amo aw op old (read_xreg h rs2) in
  let final_ram := mem_write_bytes ram pa (word_to_le_bytes w new) in
  R_hart h s ->
  R_hart h_translated translated ->
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  is_aligned va w = true ->
  is_aligned pa w = true ->
  Sail._get_Mstatus_MPV (csr_mstatus cs) = Z_to_bv 1 0 ->
  (bv_bit (csr_mstatus cs) mstatus_MPRV_bit = true ->
    exists p, priv_of_bv (bv_extract 11 2 (csr_mstatus cs)) = Some p) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  scalar_paging_registers cs eff s ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (sail_amo_access sop aq rl) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt))
    (translated, mem) ttranslate ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccAMO = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  exists trace,
    sail_run handle
      (Sail.execute_AMO (sail_amoop_of_vm op) aq rl
        (ST.Regidx rs2) (ST.Regidx rs1) (width_bytes_Z w) (ST.Regidx rd))
      (s, mkSailPhysicalMemory rom ram) Sail.RETIRE_SUCCESS
      (body, mkSailPhysicalMemory rom final_ram) trace /\
    R_hart (write_xreg h_translated rd ret) body.
Proof.
  intros board handle cs priv eff va sop h_translated mem w old ret body new final_ram
    Hrel Hrelated_translated Hsize Hrange Hvalign Halign Hmpv Hmpp HS Hpmm Hprofile Htranslate Hlegal Hallow Htable Hhtif.
  pose (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  pose (mem_final := mkSailPhysicalMemory rom final_ram).
  assert (Hx : R_xregs h s) by exact (rh_xregs h s Hrel).
  assert (Hcur : ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = pmp_sail_priv priv)
    by exact (rh_privilege h s Hrel).
  pose proof (R_mc_mstatus cs s (rh_machine_csrs h s Hrel)) as Hstatus.
  destruct (sail_board_amo_setup_from_profile board h s mem sop aq rl rs1 aw Hx Hstatus Hcur
    Hmpv Hmpp HS Hpmm Hprofile)
    as (ti & ta & tp & Hinfo & Haddr & Hpriv).
  destruct (sail_exact_board_amo_checks_from_profile ram_size cs translated rom ram pa eff sop aq rl aw
    Hsize Hrange Halign (rh_pmp h_translated translated Hrelated_translated) Hlegal Hallow Htable Hhtif)
    as (tpma & tpmp & twritable & treadable & Haligned & Hsplit & Hpma & Hpmp & Hwrite & Hread).
  destruct (sail_aligned_atomic_virtual_geometry va aw Hvalign) as [Hv _].
  destruct (sail_rX_bits_runs reject_effects translated rs2) as [tsrc Hsrc].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsrc) as Hsrc_board.
  rewrite <- ((rh_xregs h_translated translated Hrelated_translated) rs2) in Hsrc_board.
  destruct (sail_wX_bits_runs reject_effects translated rd ret) as [trd Hrd].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem_final _ _ _ _ _ _ Hrd) as Hrd_board.
  assert (Hpriv_translated :
    ST.register_lookup (ST.R_Privilege ST.cur_privilege) translated = pmp_sail_priv priv)
    by exact (rh_privilege h_translated translated Hrelated_translated).
  assert (Hpost : exists trace, sail_run handle
      (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
      (body, mem_final) (pmp_sail_priv priv) (body, mem_final) trace).
  { eexists. eapply SailRunNext with (v := pmp_sail_priv priv) (s1 := (body, mem_final)).
    - change (Some (ST.register_lookup (ST.R_Privilege ST.cur_privilege) body, (body, mem_final)) =
        Some (pmp_sail_priv priv, (body, mem_final))).
      unfold body. rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate).
      now rewrite Hpriv_translated.
    - constructor. }
  destruct Hpost as [tpost Hpost].
  destruct aw.
  - destruct (scalar_sail_execute_board_amo_w_from_runs board op aq rl rs1 rs2 rd ai
      (ST.Virtaddr va) pa ST.PBMT_PMA (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)
      (pmp_sail_priv priv) (pmp_sail_priv priv) (read_xreg h rs2)
      s s s translated body mem mem ti ta tp ttranslate tsrc trd tpost tpma tpmp twritable treadable
      Hv Haligned Hrange Hinfo Haddr Hpriv Htranslate Hpma Hsplit Hpmp Hwrite Hread
      Hsrc_board Hrd_board Hpost) as (tea & tread & twrite & Hrun).
    eexists. split; [exact Hrun |].
    now apply R_hart_write_xreg.
  - destruct (scalar_sail_execute_board_amo_d_from_runs board op aq rl rs1 rs2 rd ai
      (ST.Virtaddr va) pa ST.PBMT_PMA (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)
      (pmp_sail_priv priv) (pmp_sail_priv priv) (read_xreg h rs2)
      s s s translated body mem mem ti ta tp ttranslate tsrc trd tpost tpma tpmp twritable treadable
      Hv Haligned Hrange Hinfo Haddr Hpriv Htranslate Hpma Hsplit Hpmp Hwrite Hread
      Hsrc_board Hrd_board Hpost) as (tea & tread & twrite & Hrun).
    eexists. split; [exact Hrun |].
    now apply R_hart_write_xreg.
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_amo_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists aw op aq rl rd rs1 rs2 fetched trace,
    let raw := scalar_amo_word aw op aq rl rs1 rs2 rd in
    let w := atomic_width_to_access aw in
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    forall sys h txns tlb ic, related sys h s -> mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      bus_txns_step bus txns (sys_ram sys) (sys_ram sys) ->
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccAMO in
      let va := read_xreg h rs1 in
      (eff = PrivM -> scalar_pmm_disabled s PrivM) /\
      is_aligned va w = true /\
      exists walk pa tlb_data,
        translate_addr_direct cfg cs tlb priv AccAMO va walk (TransOk pa tlb_data) /\
        bus_txns_step bus walk (sys_ram sys) (sys_ram sys) /\
        pmp_check (csr_pmp cs) eff pa w AccAMO = true /\
        range_contains (vb_ram_base board) (vb_ram_size board) pa w = true /\
        (forall addr b, ic !! addr = Some b ->
          bv_unsigned addr < bv_unsigned pa \/
          bv_unsigned pa + width_bytes_Z w <= bv_unsigned addr)).

(** Successful AMO retirement once actual fetch and the source data access
    have been matched. *)
Definition scalar_exact_amo_ram_after aw op ram pa (data : word64) : RamState :=
  let width := atomic_width_to_access aw in
  let old := sail_amo_old_word ram pa width in
  mem_write_bytes ram pa (word_to_le_bytes width (eval_amo aw op old data)).

Theorem scalar_exact_board_amo_success_from_matched_policy_with_label
    i sys h s aw op aq rl rd rs1 rs2 fetch_bus tlb ic fetched tf walk pa tlb_data :
  let raw := scalar_amo_word aw op aq rl rs1 rs2 rd in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccAMO in
  let va := read_xreg h rs1 in
  let w := atomic_width_to_access aw in
  related sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) fetch_bus
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched tf ->
  Forall scalar_ram_load_store_success fetch_bus ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccAMO va walk (TransOk pa tlb_data) ->
  bus_txns_step bus walk (sys_ram sys) (sys_ram sys) ->
  pmp_check (csr_pmp cs) eff pa w AccAMO = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  icache_byte_matches_ram (scalar_exact_amo_ram_after aw op (sys_ram sys) pa (read_xreg h rs2)) ic ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired (fetch_bus ++ walk ++
        [(BusAMO pa w op (read_xreg h rs2), BusOk (sail_amo_old_word (sys_ram sys) pa w))]))
      h' (sys_ram sys') /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final /\
    scalar_board_controls_preserved s final.
Proof.
  intros raw sampled cs priv eff va w Hrelated Hwait Hnone Hmatch Htrace
    Hpmm_machine Halign_va Hdata Hwalk Hpmp Hrange Hwritten_cache.
  pose proof Hrelated as (Hreach & _ & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & _ & _ & _ & _ & Hpmm).
  destruct Hmatch as (Hsource_fetch & Hfetch_bus & _ & Hfetch & _ & Hcache & Hframe).
  set (sop := sail_amoop_of_vm op).
  set (sail_insn := ST.AMO (sop, aq, rl, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w, ST.Regidx rd)).
  set (ram := sys_ram sys) in *.
  set (data := read_xreg h rs2).
  set (old := sail_amo_old_word ram pa w).
  set (value := vm_amo_return aw old).
  set (ram_final := scalar_exact_amo_ram_after aw op ram pa data).
  set (txn := (BusAMO pa w op data, BusOk old)).
  set (h_fetch := set_icache (set_tlb h tlb) ic).
  set (h_read := set_icache (set_tlb h tlb_data) ic).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hwidth : 0 < width_bytes_Z w) by (destruct aw; reflexivity).
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + width_bytes_Z w <= 0x100000000).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  assert (Haligned : is_aligned pa w = true).
  { eapply translate_addr_direct_success_preserves_alignment; eassumption. }
  assert (Hpma : pma_check_access cfg pa w AccAMO false false = Some pma_ram_attrs).
  { assert (Hvalid : paddr_valid pa = true).
    { unfold paddr_valid. apply bool_decide_true.
      change (bv_unsigned pa < 72057594037927936). lia. }
    unfold pma_check_access, pma_check_range, cfg, board. rewrite Hvalid.
    rewrite (scalar_sail_board_ram_pma_lookup 0x80000000 0 pa (width_bytes_Z w) Hsize Hwidth Hlo Hhi).
    destruct aw; reflexivity. }
  assert (Hdecoded : decode32 raw = Some (I_AMO aw op aq rl rd rs1 rs2)).
  { unfold raw. apply scalar_amo_decode. }
  rewrite Hdecoded in Hsource_fetch.
  assert (Hdecode_sail : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
    fetched sail_insn fetched []).
  { unfold raw, sail_insn, sop. rewrite sail_decode_amo_symbolic. destruct aw; constructor. }
  pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hexact_controls.
  pose proof (scalar_exact_boundary_reservation _ _ _ _ Hboundary) as Hreservation.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (Hkeep : set_reservation h_read (hart_reservation h) = h_read).
  { unfold h_read. now destruct h. }
  destruct (scalar_exact_board_atomic_macro_from_fetch_and_data_translation_with_controls
     0x80000000 sys h s (input_step_no i) raw (I_AMO aw op aq rl rd rs1 rs2)
     sail_insn rd value (hart_reservation h) tlb tlb_data ic fetch_bus (walk ++ [txn])
     ram_final Hsize Hboundary Hwait Hnone)
    as (final & trace & Hlabel & Hrun & _ & Hclock & Hnext & Hcontrols).
  - cbv zeta. intros _ _ _ _.
    exact (conj Hsource_fetch (conj Hfetch_bus (ex_intro _ fetched (ex_intro _ tf
      (ex_intro _ [] (conj Hfetch (conj Hcache (conj Hframe Hdecode_sail)))))))).
  - intros body Hrelated_body Hcontrols Hbody_cache Hbody_misa Hbody_res.
    assert (Htable_body : scalar_exact_board_sv39_controls 0x80000000 body).
    { eapply scalar_exact_board_sv39_controls_frame; [|exact Hexact_controls].
      intros r Hr. apply Hcontrols. unfold scalar_exact_board_sv39_control_registers in Hr.
      unfold scalar_board_control_registers. cbn [In] in Hr |- *. tauto. }
    destruct Htable_body as [Htable Hhtif Hukte Hsse Hpbmt].
    pose proof (scalar_paging_registers_from_hart h_fetch body eff Hrelated_body Hpaging Hsatp)
      as Hpaging_body.
    assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
      (MachineWord.N_to_word 1 1) = true) by (rewrite Hbody_misa, Hmisa; reflexivity).
    assert (Hpmm_body : scalar_pmm_disabled body eff).
    { exact (scalar_board_controls_frame_pmm s body eff Hcontrols (Hpmm eff Hpmm_machine)). }
    destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
    destruct (scalar_source_atomic_direct_translation_runs_sail_with_trace board cfg h_fetch body
      (sys_rom sys) ram AccAMO (sail_amo_access sop aq rl) va walk pa tlb_data
      Hrelated_body Hbody_cache Hpaging_body (Sv39AtomicPermAMO sop aq rl) (fun _ => Hukte) Hsse Hpbmt
      (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va body ram
        (scalar_exact_board_pte_pma_regions 0x80000000 0 body Hsize Htable)
        (R_hart_pmp _ _ Hrelated_body) Hlegal Hhtif) Hdata Hwalk)
      as (translated & ttranslation & Htranslation & _ & Hnew_hart & Hnew_cache & Hnew_frame).
    assert (Hsame : R_sail_reservation (hart_reservation h) translated).
    { unfold R_sail_reservation in *. rewrite Hnew_frame by discriminate.
      now rewrite Hbody_res. }
    assert (Htable_translated :
      ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated = scalar_exact_board_pma_regions 0x80000000)
      by now rewrite Hnew_frame by discriminate.
    assert (HHtif_translated :
      ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None)
      by now rewrite Hnew_frame by discriminate.
    destruct (scalar_sail_execute_board_exact_amo 0x80000000 h_fetch body translated
      (sys_rom sys) ram aw op aq rl rs1 rs2 rd tlb_data pa ttranslation
      Hrelated_body Hnew_hart Hsize Hrange Halign_va Haligned Hmpv Hmpp HS Hpmm_body
      Hpaging_body Htranslation Hlegal Hpmp Htable_translated HHtif_translated)
      as (trace & Hexecute & _).
    exists translated, trace. split; [exact Hnew_cache|]. split; [exact Hnew_frame|].
    now rewrite (ScalarAccessBoardBareAmoEncoded.scalar_amo_keep_sail_reservation _ _ Hsame).
  - intros Hfetch_source Hsbuf.
    change (hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      h (HRetired, HBus (fetch_bus ++ walk ++ [txn]))
      (retire_to (write_xreg (set_reservation h_read (hart_reservation h)) rd value)
        (bv_add_Z (hart_pc h) 4))).
    rewrite Hkeep.
    exact (@StepUsing_AMO H translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      h fetch_bus walk 4 raw tlb ic aw op aq rl rd rs1 rs2 pa tlb_data pma_ram_attrs old
      Hwait Hnone Hfetch_source Hsbuf Halign_va Hdata Hpmp Hpma).
  - eapply bus_txns_step_append; [exact Hwalk|].
    econstructor.
    + exact (Ram_AMO (vb_ram_base board) (vb_ram_size board) pa w op data ram aw Hrange
        ltac:(destruct aw; [left|right]; split; reflexivity)).
    + constructor.
  - repeat rewrite Forall_app. repeat split.
    + eapply Forall_impl; [|exact Htrace]. intros t Ht. exact (proj2 Ht).
    + eapply Forall_impl; [|eapply scalar_direct_success_translation_load_store_trace; exact Hdata].
      intros t Ht. exact (proj2 Ht).
    + constructor; [exists old; reflexivity|constructor].
  - set (h_final := set_sbuf (retire_to
      (write_xreg (set_reservation h_read (hart_reservation h)) rd value)
      (bv_add_Z (hart_pc h) 4)) []).
    set (sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram_final)).
    pose proof Hclock as [[Hschedule _ _] _].
    exists sys_final, h_final, final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
    split; [|exact (conj Hlabel (conj Hclock Hcontrols))].
    split.
    + eapply rt_trans; [exact Hreach|].
      now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
    + split; [|exact Hnext].
      assert (Hic : hart_icache h_final = ic).
      { unfold h_final, h_read, retire_to, write_xreg.
        destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
      change (icache_byte_matches_ram ram_final (hart_icache h_final)). rewrite Hic.
      exact Hwritten_cache.
Qed.

Theorem scalar_exact_board_amo_success_from_matched_policy
    i sys h s aw op aq rl rd rs1 rs2 fetch_bus tlb ic fetched tf walk pa tlb_data :
  let raw := scalar_amo_word aw op aq rl rs1 rs2 rd in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccAMO in
  let va := read_xreg h rs1 in
  let w := atomic_width_to_access aw in
  related sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) fetch_bus
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched tf ->
  Forall scalar_ram_load_store_success fetch_bus ->
  icache_byte_matches_ram (sys_ram sys) ic ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccAMO va walk (TransOk pa tlb_data) ->
  bus_txns_step bus walk (sys_ram sys) (sys_ram sys) ->
  pmp_check (csr_pmp cs) eff pa w AccAMO = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  (forall addr b, ic !! addr = Some b ->
    bv_unsigned addr < bv_unsigned pa \/
    bv_unsigned pa + width_bytes_Z w <= bv_unsigned addr) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  cbv zeta.
  intros Hrelated Hwait Hnone Hmatch Htrace Hicache Hpmm Halign Htranslate Hwalk Hpmp Hrange Hdisjoint.
  assert (Hwritten_cache :
    icache_byte_matches_ram (scalar_exact_amo_ram_after aw op (sys_ram sys) pa (read_xreg h rs2)) ic).
  { intros addr byte Hhit.
    pose proof (Hdisjoint addr byte Hhit) as Houtside.
    unfold range_contains in Hrange. apply bool_decide_eq_true_1 in Hrange.
    change (0x80000000 <= bv_unsigned pa /\
      bv_unsigned pa + width_bytes_Z (atomic_width_to_access aw) <= 0x100000000) in Hrange.
    unfold scalar_exact_amo_ram_after.
    assert (Hlength : forall value, Z.of_nat (length (word_to_le_bytes (atomic_width_to_access aw) value)) =
      width_bytes_Z (atomic_width_to_access aw)).
    { intro value. rewrite length_word_to_le_bytes. destruct aw; reflexivity. }
    rewrite mem_write_bytes_frame.
    - exact (Hicache addr byte Hhit).
    - rewrite Hlength. change (bv_unsigned pa + width_bytes_Z (atomic_width_to_access aw) <
        18446744073709551616). lia.
    - now rewrite Hlength. }
  destruct (scalar_exact_board_amo_success_from_matched_policy_with_label
    i sys h s aw op aq rl rd rs1 rs2 fetch_bus tlb ic fetched tf walk pa tlb_data
    Hrelated Hwait Hnone Hmatch Htrace Hpmm Halign Htranslate Hwalk Hpmp Hrange Hwritten_cache)
    as (sys' & h' & final & trace & Hschedule & Hrun & Hnext & _).
  exists sys', h', final, trace. exact (conj Hschedule (conj Hrun Hnext)).
Qed.

Theorem scalar_exact_board_amo_round i sys h s :
  related sys h s ->
  scalar_exact_board_amo_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated (_ & _ & Hactive & Hdispatch & aw & op & aq & rl & rd & rs1 & rs2 &
    fetched & tf & Hactual & Hpolicy).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  assert (Hwait : hart_wait h = false)
    by exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Hpc & _ & _ & _ & _ & Hpmm).
  set (raw := scalar_amo_word aw op aq rl rs1 rs2 rd) in *.
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched tf
    Hboundary Hpaging Hsatp Hlegal Hcoherent Hpc Hactual)
    as (fetch_bus & tlb & ic & Hmatch & Htrace & Hicache).
  pose proof (proj1 Hmatch) as Hsource_fetch.
  pose proof (proj1 (proj2 Hmatch)) as Hfetch_bus.
  destruct (Hpolicy sys h fetch_bus tlb ic Hrelated eq_refl Hsource_fetch Hfetch_bus)
    as (Hpmm_machine & Halign_va & walk & pa & tlb_data & Hdata & Hwalk & Hpmp & Hrange & Hdisjoint).
  exact (scalar_exact_board_amo_success_from_matched_policy i sys h s aw op aq rl rd rs1 rs2
    fetch_bus tlb ic fetched tf walk pa tlb_data Hrelated Hwait Hnone Hmatch Htrace Hicache
    Hpmm_machine Halign_va Hdata Hwalk Hpmp Hrange Hdisjoint).
Qed.

End Replay.
