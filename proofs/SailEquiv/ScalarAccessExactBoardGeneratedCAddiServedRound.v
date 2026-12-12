(** Combine the generated C.ADDI matched-fetch round with an independently
    routed source step to obtain its exact RAM-outcome schedule. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus
  SailMacroTickResult
  SailBoardInputs
  MacroSchedule
  ICacheBoundary
  BoundaryOutcomeAgreement SeqMacroOutcome ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessSourceRoutedCAddiClassifier
  ScalarAccessSourceEmptyBufferMacro ScalarAccessSourceFetchObservationDeterminism
  ScalarAccessSourceFetchICacheDeterminism ScalarAccessSourceBoardMacro
  ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessBoardExactPmaFetchFaultSchedule
  RvcDecode RvcAddiComposition DecodedBaseALU ScalarAccessBoardDispatchRvcWrite.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section GeneratedCAddiServedRound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_generated_c_addi_served_round_of_match
    i sys sysbody h s waiting final final_mem trace
    (half : word16) (imm : bv 6) (rd : reg_id)
    (fetch_txns : list BusTxn) (tlb : TlbState) (ic : ICacheState)
    (event_txns : list BusTxn) (source_boundary : HartState) :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  rvc_ci_fields half imm rd ->
  ST.Regidx rd <> ST.Regidx rvc_x0 ->
  waiting = false ->
  sail_macro_observes_hart_outcome handle (input_step_no i) false s
    (memory sys) waiting trace HRetired ->
  final_mem = memory sys ->
  fetch_instr_direct cfg h fetch_txns
    (FetchOk 2 (zext32 half)
      (Some (vm_rvc_body (RvcBaseALU
        (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd)) rd)) tlb ic) ->
  bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) ->
  scalar_board_clocked_macro_execution board (input_step_no i) sys h s
    (scalar_source_board_tick (scalar_source_board
      (retire_rvc_body h (RvcBaseALU
        (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd)) rd tlb ic)
      sys (sys_ram sys)))
    (retire_rvc_body h (RvcBaseALU
      (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd)) rd tlb ic) final ->
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors
    (scalar_source_board_tick (scalar_source_board
      (retire_rvc_body h (RvcBaseALU
        (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd)) rd tlb ic)
      sys (sys_ram sys)))
    (retire_rvc_body h (RvcBaseALU
      (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd)) rd tlb ic) final ->
  scalar_board_controls_preserved s final ->
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 0x80000000 pa W2 = true) ->
  (forall txns result s1,
    fetch_instr_direct cfg h txns result ->
    bus_txns_step route txns sys s1 ->
    bus_txns_step ram_bus txns (sys_ram sys) (sys_ram sys) /\ s1 = sys) ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  hart_sbuf h = [] ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h (HRetired, HBus event_txns) source_boundary ->
  bus_txns_step route event_txns sys sysbody ->
  exists sys1,
    waiting = false /\ final_mem = memory sys1 /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s waiting
      sys1 source_boundary final trace (mkHartMacroObservation HRetired event_txns).
Proof.
  intros Hinvariant Hexit Hfields Hrd Hwaiting Hobserved Hmem Hfetch Hfetchbus Hclock Hfinal Hcontrols
    Hrange Hreflect Hcoherent Hempty Hstep Hroute.
  pose proof (scalar_rvc_c_addi_encoding half imm rd Hfields Hrd) as Hencoding.
  destruct Hencoding as [_ Hdecode _ _].
  destruct (scalar_source_c_addi_routed_bus_step_classified cfg
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
    0x80000000 0x80000000 h (sys_ram sys) route sys sysbody
    fetch_txns event_txns half imm rd tlb ic source_boundary
    Hfields Hrd Hrange Hreflect Hcoherent Hfetch Hfetchbus Hstep Hroute)
    as (actual_ic & Hactual_fetch & Hactual_bus & Hfinish & Hsource).
  rewrite <- Hdecode in Hfetch.
  rewrite <- Hdecode in Hactual_fetch.
  pose proof (scalar_source_coherent_compressed_fetch_icache_deterministic cfg h
    0x80000000 0x80000000 (sys_ram sys)
    event_txns (zext32 half) (decode16 half) tlb actual_ic
    fetch_txns (zext32 half) (decode16 half) tlb ic (sys_ram sys) (sys_ram sys)
    Hrange Hcoherent Hactual_fetch Hfetch Hactual_bus Hfetchbus) as Hic.
  assert (Hsource_boundary : source_boundary =
    retire_rvc_body h (RvcBaseALU
      (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd)) rd tlb ic).
  { rewrite Hic in Hsource. exact Hsource. }
  subst actual_ic.
  subst source_boundary.
  assert (Hsysbody : sysbody = sys) by exact Hfinish.
  subst sysbody.
  assert (Hnext_empty : hart_sbuf
    (retire_rvc_body h (RvcBaseALU
      (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd)) rd tlb ic) = []).
  { unfold retire_rvc_body, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0));
      cbn [set_csr set_pc bump_counters set_icache set_tlb]; exact Hempty. }
  exists (scalar_source_board_tick (scalar_source_board
    (retire_rvc_body h (RvcBaseALU
      (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd)) rd tlb ic)
    sys (sys_ram sys))).
  split; [exact Hwaiting|]. split.
  - rewrite Hmem. reflexivity.
  - constructor.
    + eapply (scalar_source_empty_buffer_bus_macro ram_bus).
      * exact Hempty.
      * exact Hnext_empty.
      * exact Hstep.
      * exact Hactual_bus.
    + rewrite Hexit. exact Hobserved.
    + exact Hclock.
    + destruct Hfinal as (Hfinal_reach & Hfinal_coherent & Hfinal_boundary).
      split; [exact Hfinal_reach|].
      split; [exact Hfinal_coherent|exact Hfinal_boundary].
    + exact Hcontrols.
Qed.

End GeneratedCAddiServedRound.
