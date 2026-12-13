(** * Raw integer source replay for translated aligned SIG stores. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SailRunDeterminism SeqMacroOutcome BoundaryOutcomeAgreement
  MacroSchedule ICacheBoundary ClockBridge IrqEquivUpdateFull ScalarAccessPointerMask ScalarAccessGeometry MemComposition
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardControls ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreRound
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreRound
  ScalarAccessExecuteStore ScalarAccessBoardExactPmaSigPlatformStoreGenerated.
Import ListNotations.
Open Scope Z_scope.
#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_integer_translated_aligned_sig_store_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic pa walk final_tlb level,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    let rs1 := bv_extract 15 5 raw in
    let rs2 := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    raw = encode_store W4 imm rs1 rs2 /\
    let va := bv_add (read_xreg h rs1) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    is_aligned va W4 = true /\
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
    pmp_check (csr_pmp cs) eff pa W4 AccStore = true /\
    translation_active cs eff = true /\
    ((pa = scalar_board_sig_version_write_pa_focused) \/
     (pa = scalar_board_sig_platform_write_pa_focused /\
      scalar_store_payload W4 (read_xreg h rs2) = scalar_sig_platform_interrupt_word level)).

Definition scalar_exact_board_source_raw_integer_translated_aligned_sig_store_input
    i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_translated_aligned_sig_store_case sys h.

Theorem scalar_exact_board_source_raw_integer_translated_aligned_sig_store_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_translated_aligned_sig_store_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros [(Hreach & Hcoherent & Hboundary) HpmmM] Hexit Htick
    (Hwait & Hnone & raw & fetch_txns & tlb & ic & pa & walk & final_tlb & level
      & Hfetch & Hbus & Hopcode & Halign & Htranslate & Hwalkbus & Hallow & Hactive & Hroute) Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Hstore_aligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Hstore_aligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  set (rs1 := bv_extract 15 5 raw) in *.
  set (rs2 := bv_extract 20 5 raw) in *.
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (va := bv_add (read_xreg h rs1) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (eff := effective_priv cs (hart_priv h) AccStore) in *.
  assert (Heff : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact HpmmM. }
  assert (Hencoded :
    scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
      (sys_rom sys) (sys_ram sys) fetch_txns
      (FetchOk 4 (encode_store W4 imm rs1 rs2)
        (decode32 (encode_store W4 imm rs1 rs2)) tlb ic)
      (ST.F_Base (encode_store W4 imm rs1 rs2)) tlb fetched t_fetch).
  { now rewrite <- Hopcode. }
  assert (Hcoherent_entry : icache_byte_matches_ram (sys_ram sys) (hart_icache h)).
  { exact Hcoherent. }
  assert (Hroute_run : exists sys_written final' trace',
    let sys_final := scalar_source_board_tick (scalar_source_board
      (retire_to (set_sbuf (set_icache (set_tlb h final_tlb) ic) [])
        (bv_add_Z (hart_pc h) 4)) sys_written (sys_ram sys)) in
    sys_rom sys_written = sys_rom sys /\
    sys_ram sys_written = sys_ram sys /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0))
      h sys (mkHartMacroObservation HRetired (fetch_txns ++ (walk ++
        [(BusStore pa W4 (zext64 (scalar_store_payload W4 (read_xreg h rs2))),
          BusOk (Z_to_bv 64 0))])))
      (retire_to (set_sbuf (set_icache (set_tlb h final_tlb) ic) [])
        (bv_add_Z (hart_pc h) 4)) sys_written /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final' (board_memory sys) trace' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) false trace' HRetired /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys_final
      (retire_to (set_sbuf (set_icache (set_tlb h final_tlb) ic) [])
        (bv_add_Z (hart_pc h) 4)) final' /\
    R_scalar_exact_board_boundary 0x80000000 sys_final
      (retire_to (set_sbuf (set_icache (set_tlb h final_tlb) ic) [])
        (bv_add_Z (hart_pc h) 4)) final' /\
    icache_byte_matches_ram (sys_ram sys_final)
      (hart_icache (retire_to (set_sbuf (set_icache (set_tlb h final_tlb) ic) [])
        (bv_add_Z (hart_pc h) 4))) /\
    scalar_board_controls_preserved s final').
  { destruct Hroute as [Hversion | (Hplatform & Hword)].
    - subst pa.
      destruct (scalar_exact_board_translated_aligned_sig_store_from_fetch
        sys h s (input_step_no i) imm rs1 rs2 tlb ic fetch_txns fetched t_fetch va walk final_tlb
        Hboundary Hwait Hnone Hencoded Hcoherent_entry eq_refl Hstatus Hpaging Hsatp Heff Hpmp
        Halign Htranslate Hwalkbus Hallow Hactive)
        as (sys_written & final' & trace' & Hrom & Hram & _ & _ & Hlabel & Hstep & Hobserve
          & Hclock & Hfinal_boundary & Hcache & Hcontrols).
      exists sys_written, final', trace'.
      split; [exact Hrom|].
      split; [exact Hram|].
      split; [exact Hlabel|].
      split; [exact Hstep|].
      split; [exact Hobserve|].
      split; [exact Hclock|].
      split; [exact Hfinal_boundary|].
      split; [exact Hcache|exact Hcontrols].
    - subst pa.
      destruct (scalar_exact_board_translated_aligned_sig_platform_store_from_fetch
        sys h s (input_step_no i) imm rs1 rs2 tlb ic fetch_txns fetched t_fetch va walk final_tlb level
        Hword Hboundary Hwait Hnone Hencoded Hcoherent_entry eq_refl Hstatus Hpaging Hsatp Heff Hpmp
        Halign Htranslate Hwalkbus Hallow Hactive)
        as (sys_written & final' & trace' & Hrom & Hram & _ & _ & Hlabel & Hstep & Hobserve
          & Hclock & Hfinal_boundary & Hcache & Hcontrols).
      exists sys_written, final', trace'.
      split; [exact Hrom|].
      split; [exact Hram|].
      split; [rewrite Hword; exact Hlabel|].
      split; [exact Hstep|].
      split; [exact Hobserve|].
      split; [exact Hclock|].
      split; [exact Hfinal_boundary|].
      split; [exact Hcache|exact Hcontrols]. }
  destruct Hroute_run as (sys_written & final' & trace' & Hrom & Hram & Hlabel & Hstep & Hobserve
    & Hclock & Hfinal_boundary & Hcache & Hcontrols).
  set (retired := retire_to (set_sbuf (set_icache (set_tlb h final_tlb) ic) [])
    (bv_add_Z (hart_pc h) 4)).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hstep)
    as (-> & -> & -> & ->).
  set (sys_final := scalar_source_board_tick (scalar_source_board retired sys_written (sys_ram sys))).
  exists sys_final, retired,
    (mkHartMacroObservation HRetired (fetch_txns ++ (walk ++
      [(BusStore pa W4 (zext64 (scalar_store_payload W4 (read_xreg h rs2))),
        BusOk (Z_to_bv 64 0))]))).
  split.
  { unfold board_memory, sys_final, scalar_source_board_tick, scalar_source_board.
    cbn. now rewrite Hrom. }
  destruct Hclock as [[Hsilent _ _] _].
  split.
  - split; [|exact (scalar_board_machine_pmm_disabled_of_controls s _ Hcontrols HpmmM)].
    split.
    + eapply rt_trans; [exact Hreach|].
      exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hsilent).
    + split; [|exact Hfinal_boundary].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache retired)).
      exact Hcache.
  - split; [split; [right; now exists sys_written|exact Hsilent]|now rewrite Hexit].
Qed.

Theorem scalar_exact_board_source_raw_integer_translated_aligned_sig_store_matcher
    initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    (scalar_exact_board_source_raw_integer_translated_aligned_sig_store_input).
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_integer_translated_aligned_sig_store_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
