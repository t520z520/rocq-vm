(** * Discharge reachable fetch before dispatching active instructions *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv LrScEquiv
  WfiBoundary MacroSchedule SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardInitialBare ScalarAccessBoardBoundary ScalarAccessBoardClockSchedule
  ScalarAccessBoardClockMisaProfile ScalarAccessBoardReservationProfile ScalarAccessBoardReservationReplay
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache ScalarAccessBoardSourceFetchTotal
  ScalarAccessBoardFetchTotal ScalarAccessBoardFetchReplay ScalarAccessBoardReachableFetch ScalarAccessSourceRamTrace
  ScalarAccessBoardReplay DirectRelaxedBoard ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardFetchFaultClocked.

Open Scope Z_scope.

Section DispatchCoverage.
Context `{FloatOps} (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition reset := scalar_board_reset_sys 0x80000000 initial_ram disk sectors.
Local Definition reset_sail := scalar_board_reset_sail_state 0x80000000.
Local Definition board_reachable sys :=
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    reset sys.
Local Definition selected_irq sys h :=
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_board_successful_fetch_coverage : Prop :=
  forall step_no sys h s txns len raw decoded final_tlb ic result,
    board_reachable sys ->
    R_scalar_board_reservation_boundary sys h s ->
    hart_wait h = false ->
    selected_irq sys h = None ->
    scalar_board_fetch_replay sys h txns (FetchOk len raw decoded final_tlb ic) result final_tlb ->
    exists sys' h' s',
      scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
      R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.

Definition scalar_board_base_fetch_coverage : Prop :=
  forall step_no sys h s txns raw final_tlb ic,
    board_reachable sys ->
    R_scalar_board_reservation_boundary sys h s ->
    hart_wait h = false ->
    selected_irq sys h = None ->
    scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) final_tlb ic)
      (ST.F_Base raw) final_tlb ->
    exists sys' h' s',
      scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
      R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.

Definition scalar_board_compressed_fetch_coverage : Prop :=
  forall step_no sys h s txns half final_tlb ic,
    board_reachable sys ->
    R_scalar_board_reservation_boundary sys h s ->
    hart_wait h = false ->
    selected_irq sys h = None ->
    scalar_board_fetch_replay sys h txns (FetchOk 2 (zext32 half) (decode16 half) final_tlb ic)
      (ST.F_RVC half) final_tlb ->
    exists sys' h' s',
      scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
      R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.

Lemma scalar_board_successful_fetch_coverage_from_base_and_compressed :
  scalar_board_base_fetch_coverage ->
  scalar_board_compressed_fetch_coverage ->
  scalar_board_successful_fetch_coverage.
Proof.
  intros Hbase Hrvc step_no sys h s txns len raw decoded final_tlb ic result
    Hreach Hprofile Hwait Hnone Hreplay.
  pose proof (proj1 (proj2 Hreplay)) as Hshape.
  inversion Hshape; subst.
  - eapply Hrvc; eassumption.
  - eapply Hbase; eassumption.
Qed.

Lemma scalar_board_active_coverage_from_fetch_dispatch :
  scalar_board_successful_fetch_coverage ->
  scalar_active_board_reservation_coverage 0x80000000 initial_ram disk sectors.
Proof.
  intro Hsuccess. apply scalar_active_board_reservation_empty_icache_suffices.
  intros step_no sys h s Hreach [Hprofile Hreservation] Hwait Hnone Hempty.
  destruct (scalar_sail_board_reachable_fetch_callback initial_ram disk sectors sys h s
      Hreach Hprofile Hempty) as (txns & source & result & final_tlb & Htrace & Hshape & Hfetch).
  assert (Hreplay : scalar_board_fetch_replay sys h txns source result final_tlb).
  { exact (conj Htrace (conj Hshape Hfetch)). }
  destruct source as [len raw decoded tlb ic | exc va tlb].
  - assert (Htlb : tlb = final_tlb) by (inversion Hshape; reflexivity).
    subst tlb. exact (Hsuccess step_no sys h s txns len raw decoded final_tlb ic result
      Hreach (conj Hprofile Hreservation) Hwait Hnone Hreplay).
  - assert (Htlb : tlb = final_tlb) by (inversion Hshape; reflexivity).
    subst tlb.
    assert (Hexact : exists exception, scalar_address_exception exc exception /\
      result = ST.F_Error (scalar_address_exception_context exception va)).
    { inversion Hshape; subst. eauto. }
    destruct Hexact as (exception & Hkind & ->).
    destruct (scalar_sail_board_reachable_fetch_fault_from_callback initial_ram disk sectors
      sys h s step_no txns exc exception va final_tlb Hreach (conj Hprofile Hreservation)
      Hwait Hnone Hkind Hfetch Htrace)
      as (sys' & h' & s' & Hround & Hsaved & [_ Hreservation']).
    exists sys', h', s'. exact (conj Hround (conj Hsaved Hreservation')).
Qed.

End DispatchCoverage.
