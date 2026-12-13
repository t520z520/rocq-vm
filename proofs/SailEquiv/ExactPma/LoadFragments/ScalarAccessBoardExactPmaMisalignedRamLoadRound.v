(** * Replay a sampled misaligned RAM LOAD with Bare data translation *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv IrqEquivUpdateFull
  MacroSchedule ICacheBoundary ScalarAccessPointerMask ScalarAccessLoadRawDecode
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardInitialBare ScalarAccessBoardReachableProfile ScalarAccessBoardReachableFetch
  BoardCurrentPcAlignment BoardEnvcfgPmmPreservation SailRunDeterminism
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan
  ScalarAccessSourceRamTrace
  ScalarAccessDecodedDataOpcode ScalarAccessBoardExactPmaMisalignedRamLoadReplay.
From RocqVMProofs.SailEquiv Require ActualResetRHart SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_bare_misaligned_ram_load_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  exists raw w signed rd rs delta fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    decode32 raw = Some (I_Load w signed rd rs delta) /\
    forall sys h txns tlb ic,
      related sys h s ->
      mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      bus_txns_step bus txns (sys_ram sys) (sys_ram sys) ->
      let cs := hart_csr h in
      let va := bv_add (read_xreg h rs) delta in
      let eff := effective_priv cs (hart_priv h) AccLoad in
      (eff = PrivM -> scalar_pmm_disabled s PrivM) /\
      translation_active cs eff = false /\
      is_aligned va w = false /\
      scalar_first_denied (scalar_physical_checks cs eff AccLoad va
        (width_bytes w) pma_ram_attrs) = None /\
      range_contains (vb_ram_base board) (vb_ram_size board) va w = true.

Lemma scalar_exact_board_prepare_sampled_base_load sys h s raw fetched t_fetch :
  let mem := board_memory sys in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  related sys h s ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  exists txns tlb ic,
    hart_wait h = false /\
    select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) = None /\
    hart_scalar_paging_profile h /\
    hart_satp_mode_legal h /\
    scalar_mstatus_mode_legal (csr_mstatus (hart_csr h)) /\
    sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) /\
    (forall eff, (eff = PrivM -> scalar_pmm_disabled s PrivM) -> scalar_pmm_disabled s eff) /\
    scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
      (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch /\
    Forall scalar_ram_load_store_success txns.
Proof.
  intros mem sampled Hrelated Hactive Hdispatch Hfetch.
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  assert (Hwait : hart_wait h = false)
    by exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hlookup.
  pose proof Hreach as Hreset_reach.
  unfold scalar_board_reset_sys in Hreset_reach.
  destruct (reachable_scalar_board_hart_profile 0x80000000 ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys h Hreset_reach Hlookup) as (_ & Hpaging & Hsatp & Hstatus & Hlegal).
  destruct (reachable_board_current_pc_bit0_clear board ActualResetRHart.reset_pc []
    initial_ram disk sectors sys eq_refl Hreset_reach) as [_ Hpc].
  pose proof (scalar_pc_half_alignment_of_bit0_clear (hart_pc h) (Hpc 0%nat h Hlookup)) as Haligned.
  pose proof (reachable_board_hart_envcfg_pmm_clear board ActualResetRHart.reset_pc []
    initial_ram disk sectors sys Hreset_reach 0%nat h Hlookup) as Henvcfg.
  destruct (sail_envcfg_pmm_disabled_from_hart h s (scalar_exact_boundary_hart _ _ _ _ Hboundary)
    Henvcfg) as (Hpmm_supervisor & Hpmm_user).
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hlegal Hcoherent Haligned)
    as (txns & source & result & tlb & expected & canonical & Htrace & Hmatched).
  destruct Hmatched as (Hsource & Hbus & Hagree & Hrun & Hhart & Hcache & Hframe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hfetch)
    as (Hresult & Hendpoint & Htrace_eq).
  pose proof (f_equal fst Hendpoint) as Hfetched. cbn in Hfetched.
  subst expected canonical.
  rewrite Hresult in Hagree, Hrun.
  inversion Hagree; subst.
  pose proof (conj Hsource (conj Hbus (conj Hagree
    (conj Hrun (conj Hhart (conj Hcache Hframe)))))) as Hmatch.
  assert (Hpmm : forall eff, (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
    scalar_pmm_disabled s eff).
  { intros [] Hmachine; [exact Hpmm_user|exact Hpmm_supervisor|exact (Hmachine eq_refl)]. }
  exists txns, tlb, ic.
  exact (conj Hwait (conj Hnone (conj Hpaging (conj Hsatp (conj Hstatus
    (conj Hlegal (conj Hpmm (conj Hmatch Htrace)))))))).
Qed.

Theorem scalar_exact_board_bare_misaligned_ram_load_round i sys h s :
  related sys h s ->
  scalar_exact_board_bare_misaligned_ram_load_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated (_ & _ & Hactive & Hdispatch & raw & w & signed & rd & rs & delta &
    fetched & t_fetch & Hfetch & Hdecode & Hpolicy).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_prepare_sampled_base_load sys h s raw fetched t_fetch
    Hrelated Hactive Hdispatch Hfetch)
    as (txns & tlb & ic & Hwait & Hnone & Hpaging & Hsatp & Hstatus & Hlegal & Hpmm & Hmatch & Htrace).
  destruct (Hpolicy sys h txns tlb ic Hrelated eq_refl (proj1 Hmatch) (proj1 (proj2 Hmatch)))
    as (Hpmm_machine & Hbare & Hmisalign & Hallow & Hrange).
  pose proof (scalar_decoded_load_opcode raw w signed rd rs delta Hdecode) as Hopcode.
  destruct (scalar_load_raw_decode raw w signed rd rs delta Hopcode Hdecode)
    as (imm & Hraw & Hdelta & Hwidth).
  subst raw delta.
  set (cs := hart_csr h).
  set (eff := effective_priv cs (hart_priv h) AccLoad).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  assert (Hranges : scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]).
  { change (translation_active cs eff = false) in Hbare. rewrite Hbare. reflexivity. }
  assert (Htranslate : translate_addr_direct cfg cs tlb (hart_priv h) AccLoad va [] (TransOk va tlb)).
  { now apply TransDirect_Bare. }
  destruct (scalar_exact_board_misaligned_ram_load_from_fetch sys h s (input_step_no i)
    w signed imm rs rd tlb ic va tlb txns [] fetched t_fetch
    Hwidth Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
    (Hpmm eff Hpmm_machine) Hmisalign Hranges Htranslate ltac:(constructor) Hallow Hrange)
    as (data_bus & final & trace & _ & _ & Hmacro & _ & [[Hschedule _ _] _] & Hexact & Hcache_post).
  set (bytes := mem_read_bytes (sys_ram sys) va (width_bytes w)).
  set (value := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes).
  set (h' := set_sbuf (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd value)
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hmacro|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [exact (Hcache_post Hcoherent)|exact Hexact].
Qed.

End Replay.
