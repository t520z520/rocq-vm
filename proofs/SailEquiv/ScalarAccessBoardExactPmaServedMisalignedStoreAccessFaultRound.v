(** * Select the exact served STORE access-fault replay from the actual source trace *)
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
  ScalarAccessBoardExactPmaMisalignedRamLoadRound ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmaFaultReplay
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchCoherence ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTwoFragmentRamStoreFaultReplay
  ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmpFaultReplay ScalarAccessServedSplitStoreRange
  ScalarAccessWriteRangeAccessFaultTrace ScalarAccessWriteRangeServedAccessFault
  ScalarAccessSourceFetchReadPrefix ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaServedTwoFragmentLoad
  ScalarAccessMisalignedRam ScalarAccessBoardRamPma RunnerSailReducedCoverage RamChunks
  ScalarAccessBoardExactPmaServedStoreInitialAccessFaultRound ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaReadOnlyStoreAccessFault.
From RocqVMProofs.SailEquiv Require
  SailPostlude ScalarAccessBoardExactPmaServedSplitStoreHighAccessFaultRound.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Local Lemma scalar_read_only_store_trace_decision (trace : list BusTxn) :
  {Forall ram_load_transaction trace} + {~ Forall ram_load_transaction trace}.
Proof.
  induction trace as [|[req resp] trace IH]; [left; constructor|].
  destruct req.
  - destruct IH as [Hread | Hwrite].
    + left. constructor; [exact I|exact Hread].
    + right. intro Hall. apply Hwrite. now inversion Hall.
  - right. intro Hall. inversion Hall as [|? ? Hload ?]. exact Hload.
  - right. intro Hall. inversion Hall as [|? ? Hload ?]. exact Hload.
Defined.

Local Lemma scalar_store_read_only_trace_end model_start model_end trace :
  bus_txns_step bus trace model_start model_end ->
  Forall ram_load_transaction trace ->
  model_end = model_start.
Proof.
  intros Hbus Hreads.
  assert (Happend : bus_txns_step bus (trace ++ []) model_start model_end) by now rewrite app_nil_r.
  destruct (scalar_ram_read_prefix (vb_ram_base board) (vb_ram_size board)
    trace [] model_start model_end Hreads Happend) as [_ Hend].
  now inversion Hend.
Qed.

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_served_misaligned_store_access_fault_admissible i s mem : Prop :=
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
      (eff = PrivM -> scalar_pmm_disabled s PrivM) /\
      is_aligned va w = false /\
      exists first data_bus fault_va final_tlb data_ram,
        ((translation_active cs eff = true /\ first = room /\ room < width) \/
         (first = width /\ scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)])) /\
        store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes data_bus
          (StoreFault ExcStoreAccessFault fault_va [] final_tlb) /\
        bus_txns_step bus data_bus (sys_ram sys) data_ram /\
        Forall scalar_ram_load_store_success data_bus /\
        (Forall ram_load_transaction data_bus ->
          scalar_store_initial_access_fault_main_memory cfg cs priv tlb va
            (Z.to_nat first) data_bus final_tlb) /\
        (translation_active cs eff = true -> room < width ->
          forall pa_low mid_tlb walk_low high_trace,
            translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
            data_bus = walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low (firstn len_low bytes)) ++ high_trace ->
            (forall addr b, ic !! addr = Some b ->
              bv_unsigned addr < bv_unsigned pa_low \/ bv_unsigned pa_low + room <= bv_unsigned addr) /\
            (forall pa_high attrs fault,
              translate_addr_direct cfg cs mid_tlb priv AccStore va_high high_trace (TransOk pa_high final_tlb) ->
              pma_check_range cfg pa_high (Z.of_nat len_high) AccStore false false = Some attrs ->
              scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high len_high attrs) = Some fault ->
              pma_mem_type attrs = MainMemory)).

Theorem scalar_exact_board_served_misaligned_store_access_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_served_misaligned_store_access_fault_admissible i s (board_memory sys) ->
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
    as (Hpmm_machine & Hodd & first & data_bus & fault_va & final_tlb & data_ram &
        Hgeometry & Hstore & Hserved_bus & Hsuccess & Hpolicy_early & Hpolicy_high).
  pose proof (scalar_decoded_store_opcode raw w rs1 rs2 delta Hdecode) as Hopcode.
  destruct (scalar_store_raw_decode raw w rs1 rs2 delta Hopcode Hdecode)
    as (imm & Hraw & Hdelta).
  subst raw delta.
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccStore).
  set (va := bv_add (read_xreg h rs1) (sext64 imm)).
  set (width := width_bytes_Z w).
  set (room := 4096 - bv_unsigned va mod 4096).
  set (len_low := Z.to_nat room).
  set (len_high := Z.to_nat (width - room)).
  set (va_high := @add_vec_int 64 va room).
  set (bytes := word_to_le_bytes w (read_xreg h rs2)).
  assert (Hbytes_width : 1 <= width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hroom_pos : 0 < room).
  { unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (_ & _ & _ & _ & _ & Hepc & Hsd & Hnonguest & Hvec & _).
  destruct (scalar_read_only_store_trace_decision data_bus) as [Hreads | Hhas_write].
  - pose proof (scalar_store_read_only_trace_end _ _ _ Hserved_bus Hreads) as ->.
    assert (Hgenerated_split :
      ((translation_active cs eff = true /\ 0 < first < width /\
          @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first)) \/
       (first = width /\ scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]))).
    { destruct Hgeometry as [(Hactive_data & Heq_first & Hcross) | Hsingle]; [left|now right].
      change (first = room) in Heq_first. subst first.
      change (room < width) in Hcross.
      split; [exact Hactive_data|]. split; [lia|].
      pose proof (sail_scalar_page_split va width Hbytes_width) as Hsplit.
      unfold scalar_first_page_bytes in Hsplit. fold room in Hsplit.
      now rewrite Z.min_r in Hsplit by lia. }
    destruct (scalar_exact_board_read_only_store_initial_access_fault_from_fetch
      sys h s (input_step_no i) w imm rs1 rs2 tlb ic fault_va final_tlb first txns data_bus
      fetched t_fetch Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
      (Hpmm eff Hpmm_machine) Hodd Hgenerated_split Hstore Hreads Hserved_bus Hsuccess
      (Hpolicy_early Hreads) Hepc Hsd (fun _ => Hnonguest) (Hvec (exception_code ExcStoreAccessFault)))
      as (final & trace & _ & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
    set (h' := apply_trap (set_icache (set_tlb h final_tlb) ic) false (exception_code ExcStoreAccessFault) fault_va).
    set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
    exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
    split.
    + eapply rt_trans; [exact Hreach|].
      now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
    + split; [|exact Hexact].
      pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache
        0x80000000 h (sys_ram sys) txns 4 (encode_store w imm rs1 rs2)
        (decode32 (encode_store w imm rs1 rs2)) tlb ic (sys_ram sys)
        ltac:(lia) Hcoherent (proj1 Hmatch) (proj1 (proj2 Hmatch)))) as Hcache.
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
      unfold h', apply_trap, take_trap. cbn beta zeta.
      destruct (_ && _); exact Hcache.
  - assert (Hcross_geometry : translation_active cs eff = true /\ room < width).
    { destruct Hgeometry as [(Hpaged & _ & Hcross) | (_ & Hsingle)]; [now split|].
      exfalso. apply Hhas_write.
      pose proof (proj1 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
        tlb va w bytes data_bus (StoreFault ExcStoreAccessFault fault_va [] final_tlb) eq_refl Hodd)
        Hstore) as Hwrite.
      change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
        (scalar_virtual_ranges (translation_active cs eff) va w) bytes data_bus
        (StoreFault ExcStoreAccessFault fault_va [] final_tlb)) in Hwrite.
      change (scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]) in Hsingle.
      rewrite Hsingle in Hwrite.
      pose proof (scalar_single_write_range_access_fault_trace _ _ _ _ _ _ _ _ _ _ _ _ Hwrite)
        as Hinitial.
      exact (ScalarAccessBoardExactPmaServedSplitStoreHighAccessFaultRound.scalar_store_access_fault_successful_trace_reads
        _ _ _ _ _ _ _ _ _ _ Hinitial Hsuccess). }
    destruct Hcross_geometry as [Hpaged Hcross].
    specialize (Hpolicy_high Hpaged Hcross).
    change (room < width) in Hcross.
    assert (Hroom : 0 < room < width).
    { split; [|exact Hcross].
      unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
    assert (Hsplit : @Sail.split_on_page_boundary 64 va width = ST.returnM (room, width - room)).
    { pose proof (sail_scalar_page_split va width Hbytes_width) as Hsplit.
      unfold scalar_first_page_bytes in Hsplit. fold room in Hsplit.
      now rewrite Z.min_r in Hsplit by lia. }
    assert (Hpmm_effective : scalar_pmm_disabled s eff).
    { apply Hpmm. intro Hmachine.
      change (translation_active cs eff = true) in Hpaged.
      rewrite Hmachine in Hpaged. discriminate. }
    destruct (scalar_paged_cross_page_load_plan (translation_active cs eff) va w Hpaged Hcross)
      as (_ & Hplan & Hlow_len & Hhigh_len).
    change ((1 <= len_low <= 8)%nat) in Hlow_len.
    change ((1 <= len_high <= 8)%nat) in Hhigh_len.
    pose proof (proj1 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
      tlb va w bytes data_bus (StoreFault ExcStoreAccessFault fault_va [] final_tlb) eq_refl Hodd)
      Hstore) as Hwrite.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) bytes data_bus
      (StoreFault ExcStoreAccessFault fault_va [] final_tlb)) in Hwrite.
    rewrite Hplan in Hwrite.
    destruct (scalar_exact_board_served_split_store_access_fault 0x80000000 cs priv tlb
      va len_low va_high len_high bytes data_bus fault_va [] final_tlb (sys_ram sys) data_ram
      ltac:(lia) ltac:(lia) Hwrite Hserved_bus) as [_ [Hfirst | Hhigh_route]].
    { exfalso. apply Hhas_write.
      eapply ScalarAccessBoardExactPmaServedSplitStoreHighAccessFaultRound.scalar_store_access_fault_successful_trace_reads; [exact Hfirst|exact Hsuccess]. }
    destruct Hhigh_route as (pa_low & mid_tlb & walk_low & high_trace & Hsrc_low & _ & Hallow_low & Hrange_low &
      Hdata_trace & Hwalk_low & _ & Hhigh_bus & Hhigh).
    destruct (Hpolicy_high pa_low mid_tlb walk_low high_trace Hsrc_low Hdata_trace) as [Hdisjoint Hmain].
    assert (Hsuccess_high : Forall scalar_ram_load_store_success high_trace).
    { rewrite Hdata_trace in Hsuccess. apply Forall_app in Hsuccess as [_ Htail].
      now apply Forall_app in Htail as [_ Hhigh_success]. }
    set (mid_ram := mem_write_bytes (sys_ram sys) pa_low (firstn len_low bytes)).
    assert (Hwalk_high : bus_txns_step bus high_trace mid_ram mid_ram).
    { assert (Hreads : Forall ram_load_transaction high_trace).
      { eapply ScalarAccessBoardExactPmaServedSplitStoreHighAccessFaultRound.scalar_store_access_fault_successful_trace_reads; [exact Hhigh|exact Hsuccess_high]. }
      assert (Hwhole : bus_txns_step bus (high_trace ++ []) mid_ram data_ram) by now rewrite app_nil_r.
      exact (proj1 (scalar_ram_read_prefix (vb_ram_base board) (vb_ram_size board)
        high_trace [] mid_ram data_ram Hreads Hwhole)). }
    set (h' := apply_trap (set_icache (set_tlb h final_tlb) ic) false (exception_code ExcStoreAccessFault) fault_va).
    set (sys' := scalar_source_board_tick (scalar_source_board h' sys mid_ram)).
    assert (Hexecution : exists final trace,
      clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
      sail_macro_step handle (input_step_no i) false (fun _ => true)
        s (board_memory sys) false final (board_memory sys') trace /\
      R_scalar_exact_board_boundary 0x80000000 sys' h' final /\
      icache_byte_matches_ram mid_ram (hart_icache h')).
    { destruct Hhigh as
        [walk Htrans_high
        |walk pa_high after_tlb Htrans_high Hdeny
        |walk pa_high after_tlb attrs fault Htrans_high Hallow_high Hdeny
        |walk pa_high after_tlb attrs fault writes Htrans_high Hallow_high Hio Hallowed Hwrite_io].
      - destruct (scalar_exact_board_two_fragment_store_high_fault_from_fetch sys h s (input_step_no i)
          w imm rs1 rs2 tlb ic pa_low mid_tlb room ExcStoreAccessFault txns walk_low walk
          fetched t_fetch Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
          Hpmm_effective Hodd Hroom Hsplit Hpaged Hsrc_low Htrans_high Hwalk_low Hwalk_high
          Hallow_low Hrange_low Hepc Hsd (fun _ => Hnonguest) (Hvec (exception_code ExcStoreAccessFault)))
          as (final & trace & _ & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact & Hcache).
        exists final, trace. exact (conj Hschedule (conj Hrun (conj Hexact (Hcache Hcoherent Hdisjoint)))).
      - assert (Hlen_int : Z.of_nat len_high = width - room) by (unfold len_high; apply Z2Nat.id; lia).
        rewrite Hlen_int in Hdeny.
        destruct (scalar_exact_board_two_fragment_store_high_pma_fault_from_fetch sys h s (input_step_no i)
          w imm rs1 rs2 tlb ic pa_low mid_tlb pa_high after_tlb room txns walk_low walk
          fetched t_fetch Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
          Hpmm_effective Hodd Hroom Hsplit Hpaged Hsrc_low Htrans_high Hwalk_low Hwalk_high
          Hallow_low Hrange_low Hdeny Hepc Hsd (fun _ => Hnonguest) (Hvec (exception_code ExcStoreAccessFault)))
          as (final & trace & _ & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact & Hcache).
        exists final, trace. exact (conj Hschedule (conj Hrun (conj Hexact (Hcache Hcoherent Hdisjoint)))).
      - pose proof (Hmain pa_high attrs fault Htrans_high Hallow_high Hdeny) as Hram.
        destruct (runner_sail_main_memory_pma_bounds 0x80000000 0 pa_high (Z.of_nat len_high)
          AccStore false false attrs Hallow_high Hram) as (Hlo & Hhi).
        assert (Hvalid : paddr_valid pa_high = true).
        { unfold paddr_valid. apply bool_decide_true.
          change (bv_unsigned pa_high < 72057594037927936). lia. }
        destruct (scalar_sail_board_ram_pma_allows 0x80000000 0 pa_high (Z.of_nat len_high)
          ltac:(lia) ltac:(lia) Hlo Hhi Hvalid) as (_ & Hcanonical & _).
        change (pma_check_range cfg pa_high (Z.of_nat len_high) AccStore false false = Some pma_ram_attrs) in Hcanonical.
        change (pma_check_range cfg pa_high (Z.of_nat len_high) AccStore false false = Some attrs) in Hallow_high.
        rewrite Hcanonical in Hallow_high. injection Hallow_high as Hattrs. subst attrs.
        assert (Hrange_high : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high len_high = true).
        { unfold sail_physical_byte_range. apply bool_decide_true. now split. }
        destruct (scalar_exact_board_two_fragment_store_high_pmp_fault_from_fetch sys h s (input_step_no i)
          w imm rs1 rs2 tlb ic pa_low mid_tlb pa_high fault after_tlb room txns walk_low walk
          fetched t_fetch Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
          Hpmm_effective Hodd Hroom Hsplit Hpaged Hsrc_low Htrans_high Hwalk_low Hwalk_high
          Hallow_low Hrange_low Hrange_high Hdeny Hepc Hsd (fun _ => Hnonguest) (Hvec (exception_code ExcStoreAccessFault)))
          as (final & trace & _ & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact & Hcache).
        exists final, trace. exact (conj Hschedule (conj Hrun (conj Hexact (Hcache Hcoherent Hdisjoint)))).
      - exfalso. cbn [scalar_drain_txns map app] in Hsuccess_high.
        apply Forall_app in Hsuccess_high as [_ Hwrites].
        exact (scalar_store_io_access_fault_not_successful _ _ _ _ Hwrite_io Hwrites). }
    destruct Hexecution as (final & trace & Hschedule & Hrun & Hexact & Hcache).
    exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
    split.
    + eapply rt_trans; [exact Hreach|].
      now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
    + exact (conj Hcache Hexact).
Qed.

End Replay.
