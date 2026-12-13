(** Exact, forward aligned BaseALU round for the bare mixed-integer schedule.

    The caller supplies the source/Sail matched-fetch callback.  This keeps
    decoding/fetch-totality outside the round proof while retaining the exact
    source endpoint and the invariant needed by the next schedule step. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions decidable.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailIrqUpdate SailPhysicalBus SailScalarPhysicalBus
  HartStateEquiv ClockBridge IrqEquivUpdateFull FenceEquiv IrqEquivTimerProfile BoundaryOutcomeAgreement SeqMacroOutcome Sv39EquivPmpScan
  DecodedBaseALU RvcBaseHalfwordFamilies BareFetch RamChunks
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessSourceRamTrace ScalarAccessBoardInitialBare
  ScalarAccessExactBoardResetRegisterSuccessorFetch
  ScalarAccessBoardExactPmaBaseAlu ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessSourceBoardMacro StepEquiv_RHartPres.

Import ListNotations.
Open Scope Z_scope.

Local Definition bare_alu_board := sail_rva20s64_board_config 0x80000000.
Local Definition bare_alu_mem sys :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bare_alu_txns sys h := fetch32_txns (sys_ram sys) (hart_pc h).
Local Definition bare_alu_retired h (c : BaseALU) rd tlb ic :=
  set_sbuf (retire_base_alu h c rd tlb ic 4) [].
Local Definition bare_alu_tick h sys :=
  scalar_source_board_tick (scalar_source_board h sys (sys_ram sys)).

Definition scalar_bare_base_alu_source_ready (h : HartState) : Prop :=
  hart_wait h = false /\ hart_priv h = PrivM /\
  csr_mie (hart_csr h) = sail_zero64 /\
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)).

Theorem scalar_exact_board_bare_base_alu_forward_round `{FloatOps}
    initial_ram disk sectors sys h s step_no (c : BaseALU) (rd : reg_id)
    raw (tlb' : TlbState) (ic : ICacheState) :
  let txns := bare_alu_txns sys h in
  let retired := bare_alu_retired h c rd tlb' ic in
  let sys' := bare_alu_tick retired sys in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_bare_base_alu_source_ready h ->
  raw = encode_base_alu c rd ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_exact_board_sv39_controls 0x80000000 sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct (board_to_platform_cfg bare_alu_board 0) h txns
      (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb' ic) /\
    bus_txns_step
      (ram_bus_step (vb_ram_base bare_alu_board) (vb_ram_size bare_alu_board))
      txns (sys_ram sys) (sys_ram sys) /\
    exists fetched ftrace,
      sail_run (sail_scalar_physical_effects bare_alu_board) (Sail.fetch tt)
        (sampled, bare_alu_mem sys) (ST.F_Base raw) (fetched, bare_alu_mem sys) ftrace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg ->
        ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct
      (board_to_platform_cfg bare_alu_board 0)
      (derive_irqs bare_alu_board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base bare_alu_board) (vb_ram_size bare_alu_board))
      h (sys_ram sys) (mkHartMacroObservation HRetired txns) retired (sys_ram sys) /\
    sail_macro_step (sail_scalar_physical_effects bare_alu_board) step_no false
      (fun _ => true) s (bare_alu_mem sys) false final (bare_alu_mem sys) trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects bare_alu_board)
      step_no false s (bare_alu_mem sys) false trace HRetired /\
    scalar_board_clocked_macro_execution bare_alu_board step_no sys h s sys' retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' retired final /\
    hart_pc retired = bv_add_Z (hart_pc h) 4 /\
    csr_pmp (hart_csr retired) = csr_pmp (hart_csr h) /\
    scalar_bare_base_alu_source_ready retired /\
    scalar_board_controls_preserved s final.
Proof.
  intros txns retired sys' Hinvariant Hready Hraw Hfetch Htxns.
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  destruct Hready as (Hwait & Hpriv & Hmie & Hlegal).
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs bare_alu_board sys 0) (clint_mtime (sys_clint sys)) = None).
  { rewrite Hpriv. apply scalar_source_select_pending_none_mie_zero. exact Hmie. }
  destruct (scalar_exact_board_base_alu_from_matched_fetch_with_controls
    0x80000000 sys h s step_no c rd raw tlb' ic txns Hboundary Hwait Hnone Hraw
    (Hfetch (sample_retirement_state (sail_mip_before_callback s))) Htxns)
    as (final & trace & Hsource & Hmacro & Houtcome & Hclock & Hboundary' & Hcontrols).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s step_no false
    Hboundary) as (_ & _ & _ & Hsample_rel & Hsample_cache & Hsample_controls & _ & Hmisa).
  assert (Hmisa_same : ST.register_lookup sail_r_misa
      (sample_retirement_state (sail_mip_before_callback s)) =
      ST.register_lookup sail_r_misa s).
  { rewrite Hmisa. symmetry.
    exact (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary). }
  destruct (Hfetch _ Hsample_rel Hsample_cache Hsample_controls Hmisa_same)
    as (Hsource_fetch & Hbus & _).
  destruct (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 raw (Some (vm_base_alu c rd)) tlb' ic (sys_ram sys)
    Hsize Hcoherent Hsource_fetch Hbus) as (Hcoherent_ic & _).
  assert (Hreach' : clos_refl_trans SysState
      (fun before after => exists event, sys_step bare_alu_board before event after)
      (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys').
  { eapply rt_trans; [exact Hreach|].
    destruct Hclock as [[Hschedule _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule). }
  assert (Hinv' : scalar_exact_board_fetch_fault_invariant initial_ram disk sectors
      sys' retired final).
  { unfold scalar_exact_board_fetch_fault_invariant.
    split; [exact Hreach'|]. split; [|exact Hboundary'].
    change (ICacheBoundary.icache_byte_matches_ram (sys_ram sys)
      (hart_icache (write_xreg (set_icache (set_tlb h tlb') ic) rd
        (base_alu_value c h)))).
    unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); exact Hcoherent_ic. }
  assert (Hcsr' : hart_csr retired = bump_counters true (hart_csr h)).
  { change (hart_csr (retire_base_alu h c rd tlb' ic 4) = bump_counters true (hart_csr h)).
    apply retire_base_alu_csr. }
  assert (Hpmp' : csr_pmp (hart_csr retired) = csr_pmp (hart_csr h)) by (rewrite Hcsr'; reflexivity).
  assert (Hready' : scalar_bare_base_alu_source_ready retired).
  { unfold scalar_bare_base_alu_source_ready. rewrite Hcsr'.
    split.
    - change (hart_wait (retire_base_alu h c rd tlb' ic 4) = false).
      rewrite retire_base_alu_wait. exact Hwait.
    - split.
      + change (hart_priv (retire_base_alu h c rd tlb' ic 4) = PrivM).
        rewrite retire_base_alu_priv. exact Hpriv.
      + exact (conj Hmie Hlegal). }
  assert (Hpc' : hart_pc retired = bv_add_Z (hart_pc h) 4).
  { unfold retired, bare_alu_retired, retire_base_alu, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  exists final, trace.
  exact (conj Hsource (conj Hmacro (conj Houtcome (conj Hclock
    (conj Hinv' (conj Hpc' (conj Hpmp' (conj Hready' Hcontrols)))))))).
Qed.
