(** * Relate typed SC retirement to its exact reservation decision and RAM result *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap base decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome ClockBridge IrqEquivUpdateFull
  SailPhysicalBus SailScalarPhysicalBus ICacheBoundary LrScEquiv
  ScalarAccessBoardControls ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaSc ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_served_sc_route sys h aw rs1 rs2 fetch_tlb (ic : ICacheState) : Prop :=
  let ram := sys_ram sys in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := read_xreg h rs1 in
  let w := atomic_width_to_access aw in
  is_aligned va w = true /\
  exists pa tlb_data walk,
    range_contains (vb_ram_base board) (vb_ram_size board) pa w = true /\
    pmp_check (csr_pmp cs) eff pa w AccStore = true /\
    translate_addr_direct cfg cs fetch_tlb priv AccStore va walk (TransOk pa tlb_data) /\
    bus_txns_step bus walk ram ram /\
    (reservation_matches cfg (hart_reservation h) pa = true ->
      icache_byte_matches_ram (scalar_exact_sc_ram_after aw true ram pa (read_xreg h rs2)) ic).

Theorem scalar_exact_board_reachable_observed_sc_from_served_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace
    raw aw aq rl rd rs1 rs2 fetch_txns fetch_tlb ic fetched t_fetch walk pa tlb_data :
  let ram := sys_ram sys in
  let cs := hart_csr h in
  let va := read_xreg h rs1 in
  let w := atomic_width_to_access aw in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace HRetired ->
  hart_wait h = false ->
  bv_extract 0 7 raw = Z_to_bv 7 0x2F ->
  decode32 raw = Some (I_SC aw aq rl rd rs1 rs2) ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    (sys_rom sys) ram fetch_txns (FetchOk 4 raw (decode32 raw) fetch_tlb ic)
    (ST.F_Base raw) fetch_tlb fetched t_fetch ->
  Forall scalar_ram_load_store_success fetch_txns ->
  is_aligned va w = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  pmp_check (csr_pmp cs) (effective_priv cs (hart_priv h) AccStore) pa w AccStore = true ->
  translate_addr_direct cfg cs fetch_tlb (hart_priv h) AccStore va walk (TransOk pa tlb_data) ->
  bus_txns_step bus walk ram ram ->
  (reservation_matches cfg (hart_reservation h) pa = true ->
    icache_byte_matches_ram (scalar_exact_sc_ram_after aw true ram pa (read_xreg h rs2)) ic) ->
    let matched := reservation_matches cfg (hart_reservation h) pa in
    let ram_after := scalar_exact_sc_ram_after aw matched ram pa (read_xreg h rs2) in
    let writeback := write_xreg
      (set_reservation (set_icache (set_tlb h tlb_data) ic) None) rd (sail_sc_result_value matched) in
    let retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys' := scalar_source_board_tick (scalar_source_board retired sys ram_after) in
    let txns := fetch_txns ++ scalar_exact_sc_data_bus aw matched pa (read_xreg h rs2) walk in
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram (mkHartMacroObservation HRetired txns) retired ram_after /\
    hart_reservation retired = None /\ R_sail_reservation None final /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' retired final /\
    waiting = false /\ final_mem = board_memory sys' /\ scalar_board_controls_preserved s final.
Proof.
  intros ram cs va w (Hinvariant & Hmachine) Hactual Hretired Hactive Hop Hdecode Hmatch Hsafe
    Halign Hrange Hpmp Htranslate Hwalk Hwritten_cache.
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final
    final_mem trace Hboundary Hactive Hactual Hretired) as Hno_irq.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & _ & _ & _ & _ & Hpmm).
  pose proof Hmatch as (Hsource & Hbus & _).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  destruct (scalar_exact_board_sc_from_matched_fetch_with_controls
    sys h s step_no raw aw aq rl rd rs1 rs2 fetch_tlb ic fetch_txns fetched t_fetch pa tlb_data walk
    Hboundary Hactive Hno_irq Hop Hdecode Hmatch Hsafe Hpaging Hsatp Hstatus Hlegal
    (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccStore) (fun _ => Hmachine))
    Halign Hrange Hpmp Htranslate Hwalk)
    as (paired & paired_trace & Hlabel & Hpaired & _ & Hclocked & Hexact & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hpaired)
    as (Hwaiting & Hend & Hmemory & _).
  subst paired.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
    fetch_txns 4 raw (decode32 raw) fetch_tlb ic ram Hsize Hcoherent Hsource Hbus)) as Hcoherent_fetch.
  set (matched := reservation_matches cfg (hart_reservation h) pa).
  set (ram_after := scalar_exact_sc_ram_after aw matched ram pa (read_xreg h rs2)).
  set (value := sail_sc_result_value matched).
  set (reserved := set_reservation (set_icache (set_tlb h tlb_data) ic) None).
  set (retired := set_sbuf (retire_to (write_xreg reserved rd value) (bv_add_Z (hart_pc h) 4)) []).
  assert (Hreservation : hart_reservation retired = None).
  { unfold retired, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hgenerated : R_sail_reservation None final).
  { rewrite <- Hreservation. exact (scalar_exact_boundary_reservation _ _ _ _ Hexact). }
  refine (conj Hlabel (conj Hreservation (conj Hgenerated (conj Hclocked
    (conj _ (conj Hwaiting (conj Hmemory Hcontrols))))))).
  split.
  - eapply rt_trans; [exact Hreach|].
    destruct Hclocked as [[Hschedule _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
  - split; [|exact Hexact].
    change (icache_byte_matches_ram ram_after (hart_icache retired)).
    assert (Hfinal_icache : hart_icache retired = ic).
    { unfold retired, retire_to, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
    rewrite Hfinal_icache.
    unfold ram_after.
    destruct matched eqn:Hmatched.
    + exact (Hwritten_cache Hmatched).
    + exact Hcoherent_fetch.
Qed.

Theorem scalar_exact_board_reachable_observed_sc_retires `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info aw aq rl rd rs1 rs2 :
  let ram := sys_ram sys in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let raw := ST.instr_info_instbits info in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  bv_extract 0 7 raw = Z_to_bv 7 0x2F ->
  decode32 raw = Some (I_SC aw aq rl rd rs1 rs2) ->
  (forall fetch_txns fetch_tlb ic,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) fetch_tlb ic) ->
    scalar_exact_board_served_sc_route sys h aw rs1 rs2 fetch_tlb ic) ->
  exists fetch_txns walk pa tlb_data ic,
    let matched := reservation_matches cfg (hart_reservation h) pa in
    let ram_after := scalar_exact_sc_ram_after aw matched ram pa (read_xreg h rs2) in
    let writeback := write_xreg
      (set_reservation (set_icache (set_tlb h tlb_data) ic) None) rd (sail_sc_result_value matched) in
    let retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys' := scalar_source_board_tick (scalar_source_board retired sys ram_after) in
    let txns := fetch_txns ++ scalar_exact_sc_data_bus aw matched pa (read_xreg h rs2) walk in
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram (mkHartMacroObservation HRetired txns) retired ram_after /\
    hart_reservation retired = None /\ R_sail_reservation None final /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' retired final /\
    waiting = false /\ final_mem = board_memory sys' /\ scalar_board_controls_preserved s final.
Proof.
  intros ram initial raw (Hinvariant & Hmachine) Hactual Hretired Htyped
    Hcompressed Hop Hdecode Hpolicy.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info raw
    Hinvariant Hactual Hretired Htyped Hcompressed eq_refl)
    as (Hactive & fetch_txns & fetch_tlb & ic & fetched & t_fetch & Hmatch & Hsafe).
  pose proof (proj1 Hmatch) as Hsource.
  destruct (Hpolicy fetch_txns fetch_tlb ic Hsource)
    as (Halign & pa & tlb_data & walk & Hrange & Hpmp & Htranslate & Hwalk & Hwritten_cache).
  pose proof (scalar_exact_board_reachable_observed_sc_from_served_fetch
    initial_ram disk sectors sys h s step_no waiting final final_mem trace raw aw aq rl rd rs1 rs2
    fetch_txns fetch_tlb ic fetched t_fetch walk pa tlb_data (conj Hinvariant Hmachine) Hactual
    Hretired Hactive Hop Hdecode Hmatch Hsafe Halign Hrange Hpmp Htranslate Hwalk Hwritten_cache)
    as Houtcome.
  exists fetch_txns, walk, pa, tlb_data, ic. exact Houtcome.
Qed.
