(** * Replay a sampled source-decoded Bare misaligned RAM STORE *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode FloatOps Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull MacroSchedule MemComposition StoreBuffer
  ScalarAccessPointerMask ScalarAccessStoreRawDecode ScalarAccessDecodedDataOpcode
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaMisalignedRamLoadRound
  ScalarAccessBoardExactPmaBareMisalignedRamStoreReplay.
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

Definition scalar_exact_board_bare_misaligned_ram_store_admissible i s mem : Prop :=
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
      let eff := effective_priv cs (hart_priv h) AccStore in
      let va := bv_add (read_xreg h rs1) delta in
      (eff = PrivM -> scalar_pmm_disabled s PrivM) /\
      translation_active cs eff = false /\
      is_aligned va w = false /\
      scalar_first_denied (scalar_physical_checks cs eff AccStore va (width_bytes w) pma_ram_attrs) = None /\
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) va (width_bytes w) = true /\
      (forall addr b, ic !! addr = Some b ->
        bv_unsigned addr < bv_unsigned va \/ bv_unsigned va + width_bytes_Z w <= bv_unsigned addr).

Theorem scalar_exact_board_bare_misaligned_ram_store_round i sys h s :
  related sys h s ->
  scalar_exact_board_bare_misaligned_ram_store_admissible i s (board_memory sys) ->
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
    as (Hpmm_machine & Hbare & Hodd & Hallow & Hrange & Hdisjoint).
  pose proof (scalar_decoded_store_opcode raw w rs1 rs2 delta Hdecode) as Hopcode.
  destruct (scalar_store_raw_decode raw w rs1 rs2 delta Hopcode Hdecode)
    as (imm & Hraw & Hdelta).
  subst raw delta.
  set (eff := effective_priv (hart_csr h) (hart_priv h) AccStore).
  destruct (scalar_exact_board_bare_misaligned_ram_store_from_fetch sys h s (input_step_no i) w imm rs1 rs2 tlb ic
    txns fetched t_fetch Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
    (Hpmm eff Hpmm_machine) Hbare Hodd Hallow Hrange)
    as (final & trace & _ & Hmacro & [[Hschedule _ _] _] & Hexact & Hcache_post).
  set (va := bv_add (read_xreg h rs1) (sext64 imm)).
  set (bytes := word_to_le_bytes w (read_xreg h rs2)).
  set (h' := set_sbuf (retire_to (set_sbuf (set_icache (set_tlb h tlb) ic)
    (sbuf_enqueue_bytes_aux va bytes)) (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (mem_write_bytes (sys_ram sys) va bytes))).
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hmacro|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [exact (Hcache_post Hcoherent Hdisjoint)|exact Hexact].
Qed.

End Replay.
