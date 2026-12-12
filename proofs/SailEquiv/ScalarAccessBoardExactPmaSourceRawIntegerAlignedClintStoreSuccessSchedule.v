(** * Replay a fetched aligned integer store served by the native CLINT. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions gmap.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  SailRunDeterminism
  ClockBridge MacroSchedule ICacheBoundary ScalarAccessPointerMask ScalarAccessGeometry MemComposition
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaSourceLabelledProjection
  IrqEquivUpdateFull
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaBareDeviceStoreWidth
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessRound.
Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_integer_aligned_clint_store_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic w pa native walk final_tlb,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    let rs1 := bv_extract 15 5 raw in
    let rs2 := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    raw = encode_store w imm rs1 rs2 /\
    let va := bv_add (read_xreg h rs1) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    is_aligned va w = true /\
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
    scalar_clint_window pa (width_bytes_Z w) /\
    sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w = Some native /\
    pmp_check (csr_pmp cs) eff pa w AccStore = true.

Definition scalar_exact_board_source_raw_integer_aligned_clint_store_input
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z) i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_aligned_clint_store_case sys h.

Theorem scalar_exact_board_source_raw_integer_aligned_clint_store_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_aligned_clint_store_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros [(Hreach & Hcoherent & Hboundary) HpmmM] Hexit Htick Hcase Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase as (Hwait & Hnone & raw & fetch_txns & tlb & ic & w & pa & native & walk & final_tlb
    & Hfetch & Hbus & Hopcode & Halign & Htranslate & Hwalk_bus & Hwindow & Hnative & Hallow).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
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
      (FetchOk 4 (encode_store w imm rs1 rs2)
        (decode32 (encode_store w imm rs1 rs2)) tlb ic)
      (ST.F_Base (encode_store w imm rs1 rs2)) tlb fetched t_fetch).
  { now rewrite <- Hopcode. }
  destruct Hwindow as [Hlo Hhi].
  assert (Hwpos : 0 < width_bytes_Z w).
  { destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  assert (Hend : bv_unsigned pa < 0x020C0000).
  { lia. }
  assert (Hstart : 0x02000000 < bv_unsigned pa + width_bytes_Z w).
  { lia. }
  destruct (scalar_exact_board_clint_translated_aligned_store_success_from_fetch
    sys h s (input_step_no i) imm rs1 rs2 tlb ic fetch_txns fetched t_fetch
    va pa w native walk final_tlb
    Hboundary Hwait Hnone Hencoded Hcoherent eq_refl Hstatus Hpaging Hsatp Heff Hpmp
    Halign Htranslate Hwalk_bus Hend Hstart Hallow Hnative)
    as (post & paired_final & paired_trace & Hrom & Hram & Heffect & Hmmio & Hlabel
      & Hpaired & Hobserves & Hclock & Hfinal_boundary & Hcache & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hpaired)
    as (-> & -> & -> & ->).
  set (retired := retire_to (set_sbuf (set_icache (set_tlb h final_tlb) ic) [])
    (bv_add_Z (hart_pc h) 4)).
  set (txn := scalar_source_device_store_txn pa w (read_xreg h rs2)).
  set (sys_final := scalar_source_board_tick (scalar_source_board retired post (sys_ram sys))).
  exists sys_final, retired,
    (mkHartMacroObservation HRetired (fetch_txns ++ (walk ++ [txn]))).
  split.
  { unfold board_memory, sys_final, scalar_source_board_tick, scalar_source_board.
    cbn. now rewrite Hrom. }
  destruct Hclock as [[Hsilent _ _] _].
  split.
  - split; [|exact (scalar_board_machine_pmm_disabled_of_controls s paired_final Hcontrols HpmmM)].
    split.
    + eapply rt_trans; [exact Hreach|].
      exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hsilent).
    + exact (conj Hcache Hfinal_boundary).
  - split; [split; [right; now exists post|exact Hsilent]|now rewrite Hexit].
Qed.

Theorem scalar_exact_board_source_raw_integer_aligned_clint_store_matcher
    initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    (scalar_exact_board_source_raw_integer_aligned_clint_store_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_integer_aligned_clint_store_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
