(** * Replay a sampled singleton RAM STORE from its served source result *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode FloatOps Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull MacroSchedule MemComposition StoreBuffer
  ScalarAccessPointerMask ScalarAccessStoreRawDecode ScalarAccessDecodedDataOpcode
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaMisalignedRamLoadRound
  ScalarAccessBoardExactPmaSingleFragmentRamStoreReplay ScalarAccessBoardExactPmaBareMisalignedRamStoreRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaSingleFragmentRamStoreRound
  ScalarAccessServedSingleStoreRange ScalarAccessBoardRamPma ScalarAccessWriteRangeSource
  ScalarAccessMisalignedRam.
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

Definition scalar_exact_board_served_single_fragment_ram_store_admissible i s mem : Prop :=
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
      (eff = PrivM -> scalar_pmm_disabled s PrivM) /\
      is_aligned va w = false /\
      scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] /\
      let bytes := word_to_le_bytes w (read_xreg h rs2) in
      exists data_bus buffer final_tlb,
        store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes data_bus
          (StoreOk buffer final_tlb) /\
        bus_txns_step bus data_bus (sys_ram sys) (sys_ram sys) /\
        buffer <> [] /\
        (forall pa, buffer = sbuf_enqueue_bytes_aux pa bytes ->
          forall addr b, ic !! addr = Some b ->
            bv_unsigned addr < bv_unsigned pa \/ bv_unsigned pa + width_bytes_Z w <= bv_unsigned addr).

Lemma scalar_exact_board_served_single_fragment_ram_store_has_route i s mem :
  scalar_exact_board_served_single_fragment_ram_store_admissible i s mem ->
  scalar_exact_board_single_fragment_ram_store_admissible initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hactive & Hdispatch & raw & w & rs1 & rs2 & delta &
    fetched & trace & Hfetch & Hdecode & Hserved).
  refine (conj Hexit (conj Htick (conj Hactive (conj Hdispatch _)))).
  exists raw, w, rs1, rs2, delta, fetched, trace.
  split; [exact Hfetch|]. split; [exact Hdecode|].
  intros sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus cs priv eff va.
  destruct (Hserved sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus)
    as (Hpmm & Hodd & Hsingle & data_bus & buffer & final_tlb & Hstore & Hdata & Hnonempty & Hdisjoint).
  refine (conj Hpmm (conj Hodd (conj Hsingle _))).
  destruct (scalar_sail_board_served_singleton_store_policy 0x80000000 cs priv tlb va w
    (read_xreg h rs2) data_bus buffer final_tlb (sys_ram sys) ltac:(lia)
    Hodd Hsingle Hstore Hdata Hnonempty)
    as (pa & Htranslate & Hwalk & Hbuffer & Hallow & Hrange).
  exists pa, final_tlb, data_bus.
  exact (conj Htranslate (conj Hwalk (conj Hallow (conj Hrange (Hdisjoint pa Hbuffer))))).
Qed.

Lemma scalar_exact_board_single_fragment_ram_store_route_is_served i s mem :
  scalar_exact_board_single_fragment_ram_store_admissible initial_ram disk sectors i s mem ->
  scalar_exact_board_served_single_fragment_ram_store_admissible i s mem.
Proof.
  intros (Hexit & Htick & Hactive & Hdispatch & raw & w & rs1 & rs2 & delta &
    fetched & trace & Hfetch & Hdecode & Hpolicy).
  refine (conj Hexit (conj Htick (conj Hactive (conj Hdispatch _)))).
  exists raw, w, rs1, rs2, delta, fetched, trace.
  split; [exact Hfetch|]. split; [exact Hdecode|].
  intros sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus cs priv eff va.
  destruct (Hpolicy sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus)
    as (Hpmm & Hodd & Hsingle & pa & final_tlb & walk & Htranslate & Hwalk & Hallow & Hrange & Hdisjoint).
  refine (conj Hpmm (conj Hodd (conj Hsingle _))).
  set (bytes := word_to_le_bytes w (read_xreg h rs2)).
  unfold sail_physical_byte_range in Hrange.
  apply bool_decide_eq_true_1 in Hrange as [Hlo Hhi].
  change (0x80000000 <= bv_unsigned pa) in Hlo.
  change (bv_unsigned pa + Z.of_nat (width_bytes w) <= 0x100000000) in Hhi.
  assert (Hwidth : 0 < Z.of_nat (width_bytes w)) by (destruct w; cbv [width_bytes]; lia).
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). lia. }
  assert (Hwrap : bv_unsigned pa + Z.of_nat (width_bytes w) < bv_modulus 64).
  { change (bv_unsigned pa + Z.of_nat (width_bytes w) < 18446744073709551616). lia. }
  destruct (scalar_sail_board_ram_pma_allows 0x80000000 0 pa (Z.of_nat (width_bytes w))
    ltac:(lia) Hwidth Hlo Hhi Hvalid) as (_ & Hpma & _).
  destruct (scalar_ram_write_range_success (vb_ram_base board) (vb_ram_size board)
    translate_addr_direct cfg cs priv tlb (sys_ram sys) va pa (width_bytes w) final_tlb
    pma_ram_attrs bytes walk Htranslate Hpma eq_refl Hallow Hlo Hhi Hwrap) as [Hwrite _].
  assert (Hbytes : width_bytes w = length bytes) by (unfold bytes; now rewrite length_word_to_le_bytes).
  replace (firstn (width_bytes w) bytes) with bytes in Hwrite
    by (rewrite Hbytes; symmetry; apply firstn_all).
  exists walk, (sbuf_enqueue_bytes_aux pa bytes), final_tlb.
  refine (conj _ (conj Hwalk (conj _ _))).
  - apply (proj2 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
      tlb va w bytes walk (StoreOk (sbuf_enqueue_bytes_aux pa bytes) final_tlb) eq_refl Hodd)).
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) bytes walk
      (StoreOk (sbuf_enqueue_bytes_aux pa bytes) final_tlb)).
    change (scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]) in Hsingle.
    now rewrite Hsingle.
  - destruct bytes as [|byte rest]; [simpl in Hbytes; lia|discriminate].
  - intros address Hbuffer.
    assert (pa = address).
    { destruct bytes as [|byte rest]; [simpl in Hbytes; lia|]. now injection Hbuffer. }
    now subst address.
Qed.

Theorem scalar_exact_board_served_single_fragment_ram_store_round i sys h s :
  related sys h s ->
  scalar_exact_board_served_single_fragment_ram_store_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated Hserved.
  apply (scalar_exact_board_single_fragment_ram_store_round initial_ram disk sectors i sys h s Hrelated).
  now apply scalar_exact_board_served_single_fragment_ram_store_has_route.
Qed.

End Replay.
