(** * Replay a sampled split STORE with a high-fragment PMP denial *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull
  MacroSchedule MemComposition ScalarAccessPointerMask ScalarAccessStoreRawDecode StoreBuffer ScalarAccessGeometry
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessDecodedDataOpcode
  ScalarAccessBoardExactPmaMisalignedRamLoadRound ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmpFaultReplay
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchCoherence ICacheBoundary.
From RocqVMProofs.SailEquiv Require SailPostlude.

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

Definition scalar_exact_board_two_fragment_store_high_pmp_fault_admissible i s mem : Prop :=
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
      let va_high := @add_vec_int 64 va room in
      let len_low := Z.to_nat room in
      let len_high := Z.to_nat (width - room) in
      let bytes := word_to_le_bytes w (read_xreg h rs2) in
      translation_active cs eff = true /\
      is_aligned va w = false /\
      room < width /\
      exists pa_low mid_tlb walk_low pa_high fault final_tlb walk_high,
        translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
        translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high final_tlb) /\
        bus_txns_step bus walk_low (sys_ram sys) (sys_ram sys) /\
        bus_txns_step bus walk_high
          (mem_write_bytes (sys_ram sys) pa_low (firstn len_low bytes))
          (mem_write_bytes (sys_ram sys) pa_low (firstn len_low bytes)) /\
        scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len_low pma_ram_attrs) = None /\
        sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len_low = true /\
        sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high len_high = true /\
        scalar_first_denied
          (scalar_physical_checks cs eff AccStore pa_high len_high pma_ram_attrs) = Some fault /\
        (forall addr b, ic !! addr = Some b ->
          bv_unsigned addr < bv_unsigned pa_low \/ bv_unsigned pa_low + room <= bv_unsigned addr).

Theorem scalar_exact_board_two_fragment_store_high_pmp_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_two_fragment_store_high_pmp_fault_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated (_ & _ & Hactive & Hdispatch & raw & w & rs1 & rs2 & delta &
    fetched & t_fetch & Hfetch & Hdecode & Hpolicy).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_prepare_sampled_base_load initial_ram disk sectors sys h s
    raw fetched t_fetch Hrelated Hactive Hdispatch Hfetch)
    as (txns & tlb & ic & Hwait & Hnone & Hpaging & Hsatp & Hstatus & Hlegal & Hpmm & Hmatch & Htrace).
  destruct (Hpolicy sys h txns tlb ic Hrelated eq_refl (proj1 Hmatch) (proj1 (proj2 Hmatch)))
    as (Hpaged & Hmisalign & Hcross & pa_low & mid_tlb & walk_low & pa_high & fault & final_tlb & walk_high &
      Hsrc_low & Hsrc_high & Hwalk_low & Hwalk_high & Hallow_low & Hrange_low & Hrange_high & Hdeny & Hdisjoint).
  pose proof (scalar_decoded_store_opcode raw w rs1 rs2 delta Hdecode) as Hopcode.
  destruct (scalar_store_raw_decode raw w rs1 rs2 delta Hopcode Hdecode)
    as (imm & Hraw & Hdelta).
  subst raw delta.
  set (cs := hart_csr h).
  set (eff := effective_priv cs (hart_priv h) AccStore).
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
  assert (Hpmm_effective : scalar_pmm_disabled s eff).
  { apply Hpmm. intro Hmachine.
    change (translation_active cs eff = true) in Hpaged.
    rewrite Hmachine in Hpaged. discriminate. }
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (_ & _ & _ & _ & _ & Hepc & Hsd & Hnonguest & Hvec & _).
  destruct (scalar_exact_board_two_fragment_store_high_pmp_fault_from_fetch sys h s (input_step_no i)
    w imm rs1 rs2 tlb ic pa_low mid_tlb pa_high fault final_tlb room txns walk_low walk_high
    fetched t_fetch Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
    Hpmm_effective Hmisalign Hroom Hsplit Hpaged Hsrc_low Hsrc_high Hwalk_low Hwalk_high
    Hallow_low Hrange_low Hrange_high Hdeny Hepc Hsd (fun _ => Hnonguest) (Hvec (exception_code ExcStoreAccessFault)))
    as (final & trace & _ & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact & Hcache).
  set (va_high := @add_vec_int 64 va room).
  set (target := scalar_fault_address va_high pa_high fault).
  set (h' := apply_trap (set_icache (set_tlb h final_tlb) ic) false (exception_code ExcStoreAccessFault) target).
  set (bytes := word_to_le_bytes w (read_xreg h rs2)).
  set (mid_ram := mem_write_bytes (sys_ram sys) pa_low (firstn (Z.to_nat room) bytes)).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys mid_ram)).
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [exact (Hcache Hcoherent Hdisjoint)|exact Hexact].
Qed.

End Replay.
