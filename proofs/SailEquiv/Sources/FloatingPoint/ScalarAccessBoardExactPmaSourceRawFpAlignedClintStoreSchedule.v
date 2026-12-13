(** * Source replay for aligned base floating-point stores served by CLINT *)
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
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaObservedFpTranslatedClintStoreFromFetch
  ScalarAccessBoardExactPmaBareDeviceStoreWidth.
From RocqVM.Bus Require Import SailInterruptGenerator.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_fp_aligned_clint_store_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw fetch_txns tlb ic fmt pa native walk final_tlb,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x27 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
    let rs := bv_extract 15 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    let w := scalar_fp_access_width fmt in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    is_aligned va w = true /\
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
    scalar_clint_window pa (width_bytes_Z w) /\
    sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w = Some native /\
    pmp_check (csr_pmp cs) eff pa w AccStore = true.

Definition scalar_exact_board_source_raw_fp_aligned_clint_store_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_fp_aligned_clint_store_case sys h.

Theorem scalar_exact_board_source_raw_fp_aligned_clint_store_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_aligned_clint_store_case sys h ->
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
    (Hwait & Hnone & Hfs & raw & fetch_txns & tlb & ic & fmt & pa & native & walk & final_tlb
      & Hfetch & Hbus & Hopcode & Hwidth & Haligned_data & Hwalk & Hwalk_bus & Hwindow & Hnative & Hallow)
    Hrun.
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
  destruct Hwindow as [Hlo Hhi].
  assert (Hend : bv_unsigned pa < 0x020C0000).
  { destruct fmt.
    - change (bv_unsigned pa + 4 <= 0x020C0000) in Hhi. lia.
    - change (bv_unsigned pa + 8 <= 0x020C0000) in Hhi. lia. }
  assert (Hstart : 0x02000000 < bv_unsigned pa + width_bytes_Z (scalar_fp_access_width fmt)).
  { destruct fmt.
    - change (0x02000000 < bv_unsigned pa + 4). lia.
    - change (0x02000000 < bv_unsigned pa + 8). lia. }
  destruct (@scalar_exact_board_observed_translated_aligned_fp_clint_store_reflects SailFloatOps
    sys h s (input_step_no i) raw fmt pa native tlb ic final_tlb walk fetch_txns fetched t_fetch
    waiting final final_mem trace Hopcode Hwidth Hfs Hend Hstart Hnative Hboundary
    Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp Heff Haligned_data Hcoherent
    Hwalk Hallow Hwalk_bus Hfixed)
    as (post & Hdevice & Hlabel & _ & Hwaiting & Hmem & Hobserved & Hclock & Hexact & Hcontrols).
  set (retired := retire_to (set_icache (set_tlb h final_tlb) ic) (bv_add_Z (hart_pc h) 4)) in *.
  set (sys_final := scalar_source_board_tick (scalar_source_board retired post (sys_ram sys))) in *.
  set (txn := scalar_source_device_store_txn pa (scalar_fp_access_width fmt)
    (read_freg h (bv_extract 20 5 raw))) in *.
  exists sys_final, retired, (mkHartMacroObservation HRetired (fetch_txns ++ (walk ++ [txn]))).
  split.
  { rewrite Hmem. unfold board_memory, sys_final, scalar_source_board_tick, scalar_source_board.
    cbn. destruct Hdevice; reflexivity. }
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

Theorem scalar_exact_board_source_raw_fp_aligned_clint_store_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_aligned_clint_store_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_aligned_clint_store_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
