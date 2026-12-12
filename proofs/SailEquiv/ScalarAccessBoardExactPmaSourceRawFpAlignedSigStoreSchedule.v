(** * Source replay for aligned base floating-point stores served by SIG *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  MacroSchedule ICacheBoundary ScalarAccessPointerMask ScalarAccessAlignedVirtualLoad
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessBoardExactPmaObservedFpBareSigStore
  ScalarAccessBoardExactPmaObservedFpTranslatedSigPlatformStore
  ScalarAccessBoardExactPmaObservedFpTranslatedSigVersionStore
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessExecuteStore.
From RocqVM.Bus Require Import SailInterruptGenerator.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_fp_aligned_sig_store_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw fetch_txns tlb ic pa sig,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x27 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 Fp32 /\
    let va := bv_add (read_xreg h (bv_extract 15 5 raw))
      (sext64 (bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw))) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    ((pa = scalar_board_sig_platform_write_pa_focused /\
      sail_sig_platform_write (sys_sig sys)
        (zext64 (scalar_store_payload W4 (read_freg h (bv_extract 20 5 raw)))) = Some sig) \/
     (pa = scalar_board_sig_version_write_pa_focused /\ sig = sys_sig sys)) /\
    pmp_check (csr_pmp cs) eff pa W4 AccStore = true /\
    ((translation_active cs eff = false /\ va = pa) \/
     (exists walk final_tlb,
       translation_active cs eff = true /\
       is_aligned va W4 = true /\
       translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) /\
       bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys))).

Definition scalar_exact_board_source_raw_fp_aligned_sig_store_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_fp_aligned_sig_store_case sys h.

Theorem scalar_exact_board_source_raw_fp_aligned_sig_store_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_aligned_sig_store_case sys h ->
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
    (Hwait & Hnone & Hfs & raw & fetch_txns & tlb & ic & pa & sig
      & Hfetch & Hbus & Hopcode & Hwidth & Hregister & Hallow & Hroute) Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  assert (Heff : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccStore)).
  { apply Hpmm. intros _. exact HpmmM. }
  set (txn := (BusStore pa W4
    (zext64 (scalar_store_payload W4 (read_freg h (bv_extract 20 5 raw)))), BusOk (Z_to_bv 64 0))).
  assert (Hreplay : exists walk final_tlb post,
    let retired := retire_to (set_icache (set_tlb h final_tlb) ic) (bv_add_Z (hart_pc h) 4) in
    let sys_final := scalar_source_board_tick (scalar_source_board retired post (sys_ram sys)) in
    sys_rom post = sys_rom sys /\
    @hart_labeled_macro_step SailFloatOps SysState translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0))
      h sys (mkHartMacroObservation HRetired (fetch_txns ++ (walk ++ [txn]))) retired post /\
    final_mem = board_memory sys /\
    sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) waiting trace HRetired /\
    @scalar_board_clocked_macro_execution SailFloatOps board (input_step_no i) sys h s sys_final retired final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
    scalar_board_controls_preserved s final).
  { destruct Hroute as [(Hbare & Hva) | (walk & final_tlb & Hpage & Halign & Hwalk & Hwalk_bus)].
    - destruct (@scalar_exact_board_observed_bare_sig_fsw_reflects SailFloatOps
        sys h s (input_step_no i) raw pa sig tlb ic fetch_txns fetched t_fetch
        waiting final final_mem trace Hopcode Hwidth Hfs Hregister Hboundary Hwait Hnone
        Hmatch Hpaging Hsatp Hstatus Hpmp Heff Hva Hcoherent Hbare Hallow Hfixed)
        as (Hlabel & _ & _ & Hmem & Hobserved & Hclock & Hexact & Hcontrols).
      exists [], tlb, (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
        (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) sig).
      cbn zeta. split; [reflexivity|].
      split; [unfold cfg, board, txn; exact Hlabel|].
      split; [exact Hmem|]. split; [exact Hobserved|].
      split; [exact Hclock|]. now split.
    - destruct Hregister as [(-> & Hwrite) | (-> & ->)].
      + destruct (@scalar_exact_board_observed_translated_sig_platform_fsw_reflects SailFloatOps
          sys h s (input_step_no i) raw sig tlb ic final_tlb walk fetch_txns fetched t_fetch
          waiting final final_mem trace Hopcode Hwidth Hfs Hwrite Hboundary Hwait Hnone
          Hmatch Hpaging Hsatp Hstatus Hpmp Heff Halign Hcoherent Hpage Hwalk Hallow Hwalk_bus Hfixed)
          as (Hlabel & _ & _ & Hmem & Hobserved & Hclock & Hexact & Hcontrols).
        exists walk, final_tlb, (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
          (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) sig).
        exact (conj eq_refl (conj Hlabel (conj Hmem (conj Hobserved
          (conj Hclock (conj Hexact Hcontrols)))))).
      + destruct (@scalar_exact_board_observed_translated_sig_version_fsw_reflects SailFloatOps
          sys h s (input_step_no i) raw tlb ic final_tlb walk fetch_txns fetched t_fetch
          waiting final final_mem trace Hopcode Hwidth Hfs Hboundary Hwait Hnone
          Hmatch Hpaging Hsatp Hstatus Hpmp Heff Halign Hcoherent Hpage Hwalk Hallow Hwalk_bus Hfixed)
          as (Hlabel & _ & _ & Hmem & Hobserved & Hclock & Hexact & Hcontrols).
        exists walk, final_tlb, sys.
        exact (conj eq_refl (conj Hlabel (conj Hmem (conj Hobserved
          (conj Hclock (conj Hexact Hcontrols)))))). }
  destruct Hreplay as (walk & final_tlb & post & Hrom & Hlabel & Hmem & Hobserved
    & Hclock & Hexact & Hcontrols).
  set (retired := retire_to (set_icache (set_tlb h final_tlb) ic) (bv_add_Z (hart_pc h) 4)) in *.
  set (sys_final := scalar_source_board_tick (scalar_source_board retired post (sys_ram sys))) in *.
  exists sys_final, retired, (mkHartMacroObservation HRetired (fetch_txns ++ (walk ++ [txn]))).
  split.
  { rewrite Hmem. unfold board_memory, sys_final, scalar_source_board_tick, scalar_source_board.
    cbn. now rewrite Hrom. }
  destruct Hclock as [[Hsilent _ _] _].
  split.
  - split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM)].
    split.
    + eapply rt_trans; [exact Hreach|].
      exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hsilent).
    + split; [|exact Hexact].
      change (icache_byte_matches_ram (sys_ram sys) ic).
      exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
        (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys)
        ltac:(lia) Hcoherent Hfetch Hbus)).
  - split; [split; [right; now exists post|exact Hsilent]|now rewrite Hexit].
Qed.

Theorem scalar_exact_board_source_raw_fp_aligned_sig_store_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_aligned_sig_store_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_aligned_sig_store_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
