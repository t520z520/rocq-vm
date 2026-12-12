(** * Replay a sampled RAM STORE crossing a virtual page boundary *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode FloatOps Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome SailPhysicalBus
  SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull MacroSchedule MemComposition StoreBuffer
  ScalarAccessPointerMask ScalarAccessStoreRawDecode ScalarAccessDecodedDataOpcode
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaMisalignedRamLoadRound
  ScalarAccessBoardExactPmaTwoFragmentRamStoreReplayWithControls ScalarAccessBoardControls ScalarAccessGeometry
  ScalarAccessBoardExactPmaSourceLabelledProjection BoundaryOutcomeAgreement SeqMacroOutcome
  ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_two_fragment_ram_store_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  exists raw w rs1 rs2 delta fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    decode32 raw = Some (I_Store w rs1 rs2 delta) /\
    forall sys h txns tlb ic,
      related sys h s ->
      mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      bus_txns_step bus txns (sys_ram sys) (sys_ram sys) ->
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccStore in
      let va := bv_add (read_xreg h rs1) delta in
      let width := width_bytes_Z w in
      let room := 4096 - bv_unsigned va mod 4096 in
      let second := width - room in
      let va_high := @add_vec_int 64 va room in
      let low_len := Z.to_nat room in
      let high_len := Z.to_nat second in
      let bytes := word_to_le_bytes w (read_xreg h rs2) in
      translation_active cs eff = true /\
      room < width /\
      exists pa_low mid_tlb walk_low pa_high final_tlb walk_high,
        let mid_ram := mem_write_bytes (sys_ram sys) pa_low (firstn low_len bytes) in
        translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
        bus_txns_step bus walk_low (sys_ram sys) (sys_ram sys) /\
        translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high final_tlb) /\
        bus_txns_step bus walk_high mid_ram mid_ram /\
        scalar_first_denied
          (scalar_physical_checks cs eff AccStore pa_low low_len pma_ram_attrs) = None /\
        scalar_first_denied
          (scalar_physical_checks cs eff AccStore pa_high high_len pma_ram_attrs) = None /\
        sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low low_len = true /\
        sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high high_len = true /\
        (forall addr b, ic !! addr = Some b ->
          (bv_unsigned addr < bv_unsigned pa_low \/ bv_unsigned pa_low + room <= bv_unsigned addr) /\
          (bv_unsigned addr < bv_unsigned pa_high \/ bv_unsigned pa_high + second <= bv_unsigned addr)).

Theorem scalar_exact_board_two_fragment_ram_store_round i sys h s :
  related sys h s ->
  scalar_exact_board_two_fragment_ram_store_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final /\
    scalar_board_controls_preserved s final /\
    exists obs,
      scalar_exact_board_source_labelled_round sys h obs sys' h' /\
      sail_macro_observes_hart_outcome handle (input_step_no i) false s
        (board_memory sys) false trace (macro_boundary_outcome obs).
Proof.
  intros Hrelated (_ & _ & Hactive & Hdispatch & raw & w & rs1 & rs2 & delta &
    fetched & t_fetch & Hfetch & Hdecode & Hpolicy).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_prepare_sampled_base_load initial_ram disk sectors sys h s
    raw fetched t_fetch Hrelated Hactive Hdispatch Hfetch)
    as (txns & tlb & ic & Hwait & Hnone & Hpaging & Hsatp & Hstatus & Hlegal & Hpmm & Hmatch & Htrace).
  destruct (Hpolicy sys h txns tlb ic Hrelated eq_refl (proj1 Hmatch) (proj1 (proj2 Hmatch)))
    as (Hpaged & Hcross & pa_low & mid_tlb & walk_low & pa_high & final_tlb & walk_high &
      Hsrc_low & Hwalk_low & Hsrc_high & Hwalk_high & Hallow_low & Hallow_high &
      Hrange_low & Hrange_high & Hdisjoint).
  pose proof (scalar_decoded_store_opcode raw w rs1 rs2 delta Hdecode) as Hopcode.
  destruct (scalar_store_raw_decode raw w rs1 rs2 delta Hopcode Hdecode)
    as (imm & Hraw & Hdelta).
  subst raw delta.
  set (eff := effective_priv (hart_csr h) (hart_priv h) AccStore).
  set (va := bv_add (read_xreg h rs1) (sext64 imm)).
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
  assert (Hodd : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    destruct (sail_scalar_virtual_ranges_agree va true w) as (first & second & Hshape & Hplan).
    fold width in Hshape. rewrite Hsplit in Hshape. injection Hshape as <- <-.
    assert (Hsecond : (0 <? width - room) = true) by (apply Z.ltb_lt; lia).
    rewrite (scalar_virtual_ranges_aligned va w true Halign), Hsecond in Hplan.
    discriminate Hplan. }
  assert (Hpmm_effective : scalar_pmm_disabled s eff).
  { apply Hpmm. intro Hmachine.
    change (translation_active (hart_csr h) eff = true) in Hpaged.
    rewrite Hmachine in Hpaged. discriminate. }
  destruct (scalar_exact_board_two_fragment_ram_store_from_fetch_with_controls sys h s (input_step_no i)
    w imm rs1 rs2 tlb ic pa_low mid_tlb pa_high final_tlb room txns walk_low walk_high
    fetched t_fetch Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
    Hpmm_effective Hodd Hroom Hsplit Hpaged Hsrc_low Hwalk_low Hsrc_high Hwalk_high
    Hallow_low Hallow_high Hrange_low Hrange_high)
    as (final & trace & Hlabel & Hmacro & Hclock & Hexact & Hcache_post & Hcontrols & Houtcome).
  set (bytes := word_to_le_bytes w (read_xreg h rs2)).
  set (low_bytes := firstn (Z.to_nat room) bytes).
  set (high_bytes := skipn (Z.to_nat room) bytes).
  set (mid_ram := mem_write_bytes (sys_ram sys) pa_low low_bytes).
  set (final_ram := mem_write_bytes mid_ram pa_high high_bytes).
  set (low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes).
  set (sbuf := sbuf_enqueue_bytes_aux pa_high high_bytes).
  set (data_bus := walk_low ++ scalar_drain_txns low_buffer ++ walk_high).
  set (h' := set_sbuf (retire_to (set_sbuf (set_icache (set_tlb h final_tlb) ic)
    sbuf) (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys final_ram)).
  destruct Hclock as [[Hschedule _ _] _].
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hmacro|].
  split.
  - split.
    + eapply rt_trans; [exact Hreach|].
      now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
    + exact (conj (Hcache_post Hcoherent Hdisjoint) Hexact).
  - split; [exact Hcontrols|].
    exists (mkHartMacroObservation HRetired ((txns ++ data_bus) ++ scalar_drain_txns sbuf)).
    split.
    + split; [left; exact Hlabel|exact Hschedule].
    + change (sail_macro_observes_hart_outcome handle (input_step_no i) false s
        (board_memory sys) false trace HRetired).
      exact Houtcome.
Qed.

End Replay.
