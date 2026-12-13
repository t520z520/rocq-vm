(** * Select a served split LOAD page-fault route at the matched fetch *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull MacroSchedule ICacheBoundary
  MemComposition ScalarAccessPointerMask ScalarAccessGeometry ScalarAccessLoadRawDecode ScalarAccessDecodedDataOpcode
  ScalarAccessBoardSourceFetchTotal ScalarAccessSourceFetchObservationDeterminism
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaMisalignedRamLoadRound
  ScalarAccessBoardExactPmaServedTwoFragmentPageFault
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowFaultRound
  ScalarAccessBoardExactPmaTwoFragmentRamLoadFaultReplay.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Local Lemma scalar_exact_board_compatible_load_fetch_tlb h ram raw txns other_txns
    tlb ic other_tlb other_ic :
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  fetch_instr_direct cfg h other_txns (FetchOk 4 raw (decode32 raw) other_tlb other_ic) ->
  bus_txns_step bus txns ram ram ->
  bus_txns_step bus other_txns ram ram ->
  tlb = other_tlb.
Proof.
  intros Hcoherent Hfetch Hother Hserved Hother_served.
  assert (Hrange : forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains (vb_ram_base board) (vb_ram_size board) pa W2 = true).
  { intro pa. exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
      0x80000000 0 pa W2 ltac:(lia))). }
  pose proof (scalar_source_coherent_fetch_observation_deterministic
    cfg h (vb_ram_base board) (vb_ram_size board) ram txns other_txns
    (FetchOk 4 raw (decode32 raw) tlb ic) (FetchOk 4 raw (decode32 raw) other_tlb other_ic)
    ram ram Hrange Hcoherent Hfetch Hother Hserved Hother_served) as Hsame.
  now inversion Hsame.
Qed.

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_served_split_load_page_fault_admissible i s mem : Prop :=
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
    forall sys h,
      related sys h s ->
      mem = board_memory sys ->
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccLoad in
      let va := bv_add (read_xreg h rs) delta in
      let room := 4096 - bv_unsigned va mod 4096 in
      translation_active cs eff = true /\
      room < width_bytes_Z w /\
      exists source_fetch tlb ic data_bus fault_va final_tlb,
        fetch_instr_direct cfg h source_fetch (FetchOk 4 raw (decode32 raw) tlb ic) /\
        bus_txns_step bus source_fetch (sys_ram sys) (sys_ram sys) /\
        load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_bus
          (LoadFault ExcLoadPageFault fault_va final_tlb) /\
        bus_txns_step bus data_bus (sys_ram sys) (sys_ram sys).

Theorem scalar_exact_board_served_split_load_page_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_served_split_load_page_fault_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated (_ & _ & Hactive & Hdispatch & raw & w & signed & rd & rs & delta &
    fetched & t_fetch & Hfetch & Hdecode & Hserved).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_prepare_sampled_base_load initial_ram disk sectors sys h s
    raw fetched t_fetch Hrelated Hactive Hdispatch Hfetch)
    as (txns & tlb & ic & Hwait & Hnone & Hpaging & Hsatp & Hstatus & Hlegal & Hpmm & Hmatch & Htrace).
  destruct (Hserved sys h Hrelated eq_refl) as
    (Hpaged & Hcross & source_fetch & source_tlb & source_ic & data_bus & fault_va & final_tlb &
      Hsource_fetch & Hsource_bus & Hload & Hdata).
  assert (Htlb_eq : source_tlb = tlb).
  { eapply scalar_exact_board_compatible_load_fetch_tlb; [exact Hcoherent | exact Hsource_fetch
      | exact (proj1 Hmatch) | exact Hsource_bus | exact (proj1 (proj2 Hmatch))]. }
  subst source_tlb.
  pose proof (scalar_decoded_load_opcode raw w signed rd rs delta Hdecode) as Hopcode.
  destruct (scalar_load_raw_decode raw w signed rd rs delta Hopcode Hdecode)
    as (imm & Hraw & Hdelta & Hwidth_valid).
  subst raw delta.
  set (cs := hart_csr h).
  set (eff := effective_priv cs (hart_priv h) AccLoad).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (width := width_bytes_Z w).
  set (room := 4096 - bv_unsigned va mod 4096).
  change (room < width) in Hcross.
  assert (Hroom : 0 < room < width).
  { split; [|exact Hcross].
    unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
  assert (Hbytes_width : 1 <= width <= 8).
  { destruct w; cbv [width width_bytes_Z width_bytes]; lia. }
  assert (Hsplit : @Sail.split_on_page_boundary 64 va width = ST.returnM (room, width - room)).
  { pose proof (sail_scalar_page_split va width Hbytes_width) as Hsplit.
    unfold scalar_first_page_bytes in Hsplit. fold room in Hsplit.
    now rewrite Z.min_r in Hsplit by lia. }
  assert (Hpmm_effective : scalar_pmm_disabled s eff).
  { apply Hpmm. intro Hmachine.
    change (translation_active cs eff = true) in Hpaged.
    rewrite Hmachine in Hpaged. discriminate. }
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (_ & _ & _ & _ & _ & Hepc & Hsd & Hnonguest & Hvec & _).
  assert (Hcache : icache_byte_matches_ram (sys_ram sys) ic).
  { pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache
      0x80000000 h (sys_ram sys) txns 4 (encode_load w signed imm rs rd)
      (decode32 (encode_load w signed imm rs rd)) tlb ic (sys_ram sys)
      ltac:(lia) Hcoherent (proj1 Hmatch) (proj1 (proj2 Hmatch)))) as Hcache.
    exact Hcache. }
  assert (Hfinish : forall data_tlb trap_va final trace,
    let h' := apply_trap (set_icache (set_tlb h data_tlb) ic) false
      (exception_code ExcLoadPageFault) trap_va in
    let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' ->
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace ->
    R_scalar_exact_board_boundary 0x80000000 sys' h' final ->
    exists sys' h' final trace,
      clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
      sail_macro_step handle (input_step_no i) false (fun _ => true)
        s (board_memory sys) false final (board_memory sys') trace /\
      related sys' h' final).
  { intros data_tlb trap_va final trace h' sys' Hschedule Hrun Hexact.
    exists sys', h', final, trace. split; [exact Hschedule |]. split; [exact Hrun |].
    split.
    - eapply rt_trans; [exact Hreach |].
      now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
    - split; [|exact Hexact].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
      unfold h', apply_trap, take_trap. cbn beta zeta.
      destruct (_ && _); exact Hcache. }
  destruct (scalar_exact_board_served_two_fragment_load_page_fault_policy
    sys h s tlb va w data_bus fault_va final_tlb Hboundary Hpaged Hcross Hload Hdata)
    as [(walk & Hdata_trace & Htranslation & Hwalk & Hfault_va & Hfault_tlb) |
        (pa_low & mid_tlb & walk_low & reads_low & loaded_low & walk_high & Hdata_trace &
          Hsrc_low & Hwalk_low & _ & _ & _ & Hallow & Hrange & Hsrc_high & Hwalk_high &
          Hfault_va & Hfault_tlb)].
  - subst data_bus fault_va final_tlb.
    destruct (scalar_exact_board_two_fragment_load_low_fault_from_fetch sys h s (input_step_no i)
      w signed imm rs rd tlb ic room ExcLoadPageFault txns walk
      fetched t_fetch Hwidth_valid Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
      Hpmm_effective Hroom Hsplit Hpaged Htranslation Hwalk Hepc Hsd (fun _ => Hnonguest)
      (Hvec (exception_code ExcLoadPageFault)))
      as (final & trace & _ & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
    exact (Hfinish tlb va final trace Hschedule Hrun Hexact).
  - subst data_bus fault_va final_tlb.
    destruct (scalar_exact_board_two_fragment_load_high_fault_from_fetch sys h s (input_step_no i)
      w signed imm rs rd tlb ic pa_low mid_tlb room ExcLoadPageFault txns walk_low walk_high
      fetched t_fetch Hwidth_valid Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
      Hpmm_effective Hroom Hsplit Hpaged Hsrc_low Hsrc_high Hwalk_low Hwalk_high
      Hallow Hrange Hepc Hsd (fun _ => Hnonguest) (Hvec (exception_code ExcLoadPageFault)))
      as (served_reads & final & trace & _ & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
    exact (Hfinish mid_tlb (@add_vec_int 64 va room) final trace Hschedule Hrun Hexact).
Qed.

End Replay.
