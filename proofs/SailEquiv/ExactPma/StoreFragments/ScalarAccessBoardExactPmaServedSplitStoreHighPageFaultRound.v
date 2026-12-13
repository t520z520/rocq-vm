(** * Sampled served high-page STORE fault after a committed RAM fragment *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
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
  ScalarAccessBoardExactPmaMisalignedRamLoadRound ScalarAccessBoardExactPmaTwoFragmentRamStoreFaultReplay
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchCoherence ICacheBoundary
  ScalarAccessBoardExactPmaTwoFragmentRamStoreFaultRound ScalarAccessSourceGeometry
  ScalarAccessWriteRangeServedPageFault ScalarAccessWriteRangeSource ScalarAccessMisalignedRam
  RunnerSailReducedCoverage ScalarAccessBoardRamPma WfiEquiv
  ScalarAccessServedStoreFragmentPma ScalarAccessSourceFetchReadPrefix.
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

Definition scalar_exact_board_served_split_store_high_page_fault_admissible i s mem : Prop :=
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
      let room := 4096 - bv_unsigned va mod 4096 in
      let va_high := @add_vec_int 64 va room in
      let len_low := Z.to_nat room in
      let bytes := word_to_le_bytes w (read_xreg h rs2) in
      translation_active cs eff = true /\
      is_aligned va w = false /\
      room < width_bytes_Z w /\
      exists data_bus final_tlb final_ram,
        store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes data_bus
          (StoreFault ExcStorePageFault va_high [] final_tlb) /\
        bus_txns_step bus data_bus (sys_ram sys) final_ram /\
        (forall pa_low attrs mid_tlb walk_low writes_low sbuf_low walk_high,
          translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
          pma_check_range cfg pa_low (Z.of_nat len_low) AccStore false false = Some attrs ->
          data_bus = walk_low ++ writes_low ++ scalar_drain_txns sbuf_low ++ walk_high ->
          (forall addr b, ic !! addr = Some b ->
            bv_unsigned addr < bv_unsigned pa_low \/ bv_unsigned pa_low + room <= bv_unsigned addr)).

Lemma scalar_exact_board_served_split_store_high_page_fault_has_route i s mem :
  scalar_exact_board_served_split_store_high_page_fault_admissible i s mem ->
  scalar_exact_board_two_fragment_store_high_fault_admissible initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hactive & Hdispatch & raw & w & rs1 & rs2 & delta &
    fetched & trace & Hfetch & Hdecode & Hserved).
  refine (conj Hexit (conj Htick (conj Hactive (conj Hdispatch _)))).
  exists raw, w, rs1, rs2, delta, fetched, trace.
  split; [exact Hfetch|]. split; [exact Hdecode|].
  intros sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus
    cs priv eff va width room va_high len_low bytes.
  destruct (Hserved sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus)
    as (Hpaged & Halign & Hcross & data_bus & final_tlb & final_ram & Hstore & Hdata & Hselected).
  refine (conj Hpaged (conj Halign (conj Hcross _))).
  assert (Hroom : 0 < room).
  { unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
  assert (Hlen : Z.of_nat len_low = room) by (unfold len_low; apply Z2Nat.id; lia).
  assert (Hwidth : 1 <= width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hranges : scalar_virtual_ranges (translation_active cs eff) va w =
    [(va, len_low); (va_high, Z.to_nat (width - room))]).
  { change (translation_active cs eff = true) in Hpaged.
    rewrite Hpaged.
    destruct (sail_scalar_virtual_ranges_agree va true w) as (first & second & Hsplit & Hplan).
    pose proof (sail_scalar_page_split va width Hwidth) as Hshape.
    unfold scalar_first_page_bytes in Hshape. fold room in Hshape.
    change (room < width) in Hcross.
    rewrite Z.min_r in Hshape by lia.
    fold width in Hsplit. rewrite Hshape in Hsplit. injection Hsplit as <- <-.
    assert (Hsecond : (0 <? width - room) = true) by (apply Z.ltb_lt; lia).
    rewrite Hsecond in Hplan. exact Hplan. }
  pose proof (proj1 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
    tlb va w bytes data_bus (StoreFault ExcStorePageFault va_high [] final_tlb)
    eq_refl Halign) Hstore) as Hwrite.
  change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w) bytes data_bus
    (StoreFault ExcStorePageFault va_high [] final_tlb)) in Hwrite.
  rewrite Hranges in Hwrite.
  destruct (scalar_two_write_ranges_page_fault_served (vb_ram_base board) (vb_ram_size board)
    cfg cs priv [] tlb va len_low va_high (Z.to_nat (width - room)) bytes data_bus va_high
    [] final_tlb (sys_ram sys) final_ram eq_refl Hwrite Hdata) as
    [(walk_low & _ & _ & Hbad & _) |
     (pa_low & attrs & mid_tlb & walk_low & writes_low & sbuf_low & walk_high & low_buffer & mid_ram &
       Htranslate & Hpma & Hallow & Hwrite_low & Hhigh & Htrace & _ & _ & _ & Hroute)].
  { exfalso. revert Hbad. unfold va_high.
    rewrite sail_scalar_address_offset. apply bv_add_Z_neq_self; [lia|].
    change (room < 18446744073709551616). change (room < width) in Hcross. lia. }
  pose proof (Hselected pa_low attrs mid_tlb walk_low writes_low sbuf_low walk_high
    Htranslate Hpma Htrace) as Hdisjoint.
  assert (Hmain : pma_mem_type attrs = MainMemory).
  { rewrite Htrace in Hdata.
    pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccStore va walk_low
      (TransOk pa_low mid_tlb) Htranslate) as Hreads.
    destruct (scalar_ram_read_prefix (vb_ram_base board) (vb_ram_size board) walk_low
      (writes_low ++ scalar_drain_txns sbuf_low ++ walk_high) (sys_ram sys) final_ram
      Hreads Hdata) as [_ Hserved_writes].
    exact (scalar_exact_board_served_store_fragment_is_main_memory 0x80000000 cs eff pa_low len_low
      attrs bytes writes_low sbuf_low (scalar_drain_txns sbuf_low ++ walk_high) (sys_ram sys) final_ram
      ltac:(lia) Hpma Hwrite_low Hserved_writes). }
  destruct (runner_sail_main_memory_pma_bounds 0x80000000 0 pa_low (Z.of_nat len_low)
    AccStore false false attrs Hpma Hmain) as (Hlo & Hhi).
  assert (Hwrap : bv_unsigned pa_low + Z.of_nat len_low < bv_modulus 64).
  { change (bv_unsigned pa_low + Z.of_nat len_low < 18446744073709551616). lia. }
  destruct (Hroute Hmain Hlo Hhi Hwrap)
    as (_ & _ & Hbuffer & _ & Hwalk_low & Hdrain & Hwalk_high & _).
  assert (Hvalid : paddr_valid pa_low = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa_low < 72057594037927936). lia. }
  destruct (scalar_sail_board_ram_pma_allows 0x80000000 0 pa_low (Z.of_nat len_low)
    ltac:(lia) ltac:(lia) Hlo Hhi Hvalid) as (_ & Hram_pma & _).
  change (pma_check_range cfg pa_low (Z.of_nat len_low) AccStore false false = Some pma_ram_attrs)
    in Hram_pma.
  rewrite Hram_pma in Hpma. injection Hpma as <-.
  set (ram_low := mem_write_bytes (sys_ram sys) pa_low (firstn len_low bytes)).
  assert (Hcanonical_drain : bus_txns_step bus (scalar_drain_txns low_buffer) (sys_ram sys) ram_low).
  { rewrite Hbuffer. exact (scalar_ram_write_fragment_drains
      (vb_ram_base board) (vb_ram_size board) (sys_ram sys) pa_low len_low bytes Hlo Hhi Hwrap). }
  assert (Hram_eq : ram_low = mid_ram).
  { pose proof (ram_bus_txns_step_split (vb_ram_base board) (vb_ram_size board)
      (scalar_drain_txns low_buffer) [] (sys_ram sys) ram_low mid_ram Hcanonical_drain
      ltac:(rewrite app_nil_r; exact Hdrain)) as Hempty.
    now inversion Hempty. }
  exists pa_low, mid_tlb, walk_low, ExcStorePageFault, walk_high.
  split; [exact Htranslate|]. split; [exact Hhigh|]. split; [exact Hwalk_low|].
  split; [change (bus_txns_step bus walk_high ram_low ram_low); now rewrite Hram_eq|]. split; [exact Hallow|]. split; [|exact Hdisjoint].
  unfold sail_physical_byte_range. apply bool_decide_true. now split.
Qed.

Theorem scalar_exact_board_served_split_store_high_page_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_served_split_store_high_page_fault_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated Hserved.
  apply (scalar_exact_board_two_fragment_store_high_fault_round initial_ram disk sectors i sys h s Hrelated).
  now apply scalar_exact_board_served_split_store_high_page_fault_has_route.
Qed.

End Replay.
