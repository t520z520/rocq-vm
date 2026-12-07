(** * Replay a sampled split RAM STORE from its served source result *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode FloatOps Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull MacroSchedule MemComposition StoreBuffer
  ScalarAccessPointerMask ScalarAccessStoreRawDecode ScalarAccessDecodedDataOpcode
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaMisalignedRamLoadRound
  ScalarAccessBoardExactPmaTwoFragmentRamStoreReplay ScalarAccessGeometry
  ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTwoFragmentRamStoreRound
  ScalarAccessBoardExactPmaServedTwoFragmentLoad ScalarAccessMisalignedRam ScalarAccessServedSplitStoreRange.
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

Definition scalar_exact_board_served_split_ram_store_admissible i s mem : Prop :=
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
      exists data_bus buffer final_tlb data_ram,
        store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes data_bus
          (StoreOk buffer final_tlb) /\
        bus_txns_step bus data_bus (sys_ram sys) data_ram /\
        buffer <> [] /\
        (forall pa_low mid_tlb walk_low pa_high walk_high,
          translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
          translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high final_tlb) ->
          data_bus = walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low (firstn low_len bytes)) ++ walk_high ->
          buffer = sbuf_enqueue_bytes_aux pa_high (firstn high_len (skipn low_len bytes)) ->
          forall addr b, ic !! addr = Some b ->
            (bv_unsigned addr < bv_unsigned pa_low \/ bv_unsigned pa_low + room <= bv_unsigned addr) /\
            (bv_unsigned addr < bv_unsigned pa_high \/ bv_unsigned pa_high + second <= bv_unsigned addr)).

Lemma scalar_exact_board_served_split_ram_store_has_route i s mem :
  scalar_exact_board_served_split_ram_store_admissible i s mem ->
  scalar_exact_board_two_fragment_ram_store_admissible initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hactive & Hdispatch & raw & w & rs1 & rs2 & delta &
    fetched & trace & Hfetch & Hdecode & Hserved).
  refine (conj Hexit (conj Htick (conj Hactive (conj Hdispatch _)))).
  exists raw, w, rs1, rs2, delta, fetched, trace.
  split; [exact Hfetch|]. split; [exact Hdecode|].
  intros sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus cs priv eff va width room second va_high low_len high_len bytes.
  destruct (Hserved sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus)
    as (Hpaged & Hcross & data_bus & buffer & final_tlb & data_ram & Hstore & Hdata & Hnonempty & Hdisjoint).
  refine (conj Hpaged (conj Hcross _)).
  destruct (scalar_paged_cross_page_load_plan (translation_active cs eff) va w Hpaged Hcross)
    as (Hodd & Hplan & Hlow_len & Hhigh_len).
  change ((1 <= low_len <= 8)%nat) in Hlow_len.
  change ((1 <= high_len <= 8)%nat) in Hhigh_len.
  pose proof (proj1 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
    tlb va w bytes data_bus (StoreOk buffer final_tlb) eq_refl Hodd) Hstore) as Hwrite.
  change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w) bytes data_bus (StoreOk buffer final_tlb)) in Hwrite.
  rewrite Hplan in Hwrite.
  destruct (scalar_served_split_ram_store_ranges 0x80000000 cs priv tlb va low_len va_high high_len
    bytes data_bus buffer final_tlb (sys_ram sys) data_ram ltac:(lia) ltac:(lia) ltac:(lia)
    Hwrite Hdata Hnonempty)
    as (pa_low & mid_tlb & walk_low & pa_high & walk_high & Htrans_low & Hwalk_low & Htrans_high &
      Hwalk_high & Hallow_low & Hallow_high & Hrange_low & Hrange_high & Htrace & Hbuffer & _).
  exists pa_low, mid_tlb, walk_low, pa_high, final_tlb, walk_high.
  pose proof (Hdisjoint pa_low mid_tlb walk_low pa_high walk_high Htrans_low Htrans_high Htrace Hbuffer) as Hcache.
  exact (conj Htrans_low (conj Hwalk_low (conj Htrans_high (conj Hwalk_high
    (conj Hallow_low (conj Hallow_high (conj Hrange_low (conj Hrange_high Hcache)))))))).
Qed.

Theorem scalar_exact_board_served_split_ram_store_round i sys h s :
  related sys h s ->
  scalar_exact_board_served_split_ram_store_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated Hserved.
  apply (scalar_exact_board_two_fragment_ram_store_round initial_ram disk sectors i sys h s Hrelated).
  now apply scalar_exact_board_served_split_ram_store_has_route.
Qed.

End Replay.
