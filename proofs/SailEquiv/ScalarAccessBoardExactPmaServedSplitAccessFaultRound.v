(** * Replay a served split LOAD access fault at the matched fetch *)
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
  ScalarAccessBoardExactPmaServedTwoFragmentAccessFault
  ScalarAccessBoardExactPmaServedTwoFragmentLoad ScalarAccessBoardMainMemoryReadFault
  ScalarAccessBoardExactPmaRamRange ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowFaultRound
  ScalarAccessBoardExactPmaTwoFragmentRamLoadFaultReplay
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmaFaultRound
  ScalarAccessBoardExactPmaTwoFragmentRamLoadHighPmaFaultRound
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmpFaultRound
  ScalarAccessBoardExactPmaTwoFragmentRamLoadHighPmpFaultRound.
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

(** A physical failure must have selected MainMemory at the failing
    fragment. Translation or PMA faults do not need this premise. *)
Local Definition served_fault_chunks_main_memory cs priv tlb va len trace fault_va final_tlb : Prop :=
  forall pa attrs walk reads fault,
    trace = walk ++ reads ->
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa final_tlb) ->
    pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some attrs ->
    scalar_read_chunks [] (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa len attrs)
      reads (inr fault) ->
    fault_va = scalar_fault_address va pa fault ->
    pma_mem_type attrs = MainMemory.

Local Definition served_split_fault_chunks_main_memory cs priv tlb va w data_bus fault_va final_tlb : Prop :=
  let room := 4096 - bv_unsigned va mod 4096 in
  let va_high := @add_vec_int 64 va room in
  let len_low := Z.to_nat room in
  let len_high := Z.to_nat (width_bytes_Z w - room) in
  served_fault_chunks_main_memory cs priv tlb va len_low data_bus fault_va final_tlb /\
  forall mid_tlb prefix tail bytes,
    data_bus = prefix ++ tail ->
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, len_low)] prefix
      (LoadOk bytes mid_tlb) ->
    served_fault_chunks_main_memory cs priv mid_tlb va_high len_high tail fault_va final_tlb.

Local Lemma scalar_exact_board_served_access_fault_ram_chunk_route sys h s pa len attrs reads fault :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let ram := sys_ram sys in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  (1 <= len <= 8)%nat ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa len attrs) reads (inr fault) ->
  bus_txns_step bus reads ram ram ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true /\
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = Some fault.
Proof.
  intros cs eff ram Hboundary Hlen Hpma Hmain Hread Hserved.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  destruct (scalar_exact_board_served_main_memory_load_chunk_fault 0x80000000 cs eff pa len
    attrs reads fault ram Hsize Hpma Hmain Hread Hserved) as (Hrange & Hdeny).
  pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hcontrols.
  pose proof (scalar_exact_board_sv39_pma _ _ Hcontrols) as Htable.
  destruct (scalar_exact_board_ram_range_permissions 0x80000000 s pa len false
    Hsize Hlen Hrange Htable) as (Hram_pma & _).
  change (pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some pma_ram_attrs) in Hram_pma.
  rewrite Hram_pma in Hpma. inversion Hpma. subst attrs.
  exact (conj Hrange Hdeny).
Qed.

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_served_split_load_access_fault_admissible i s mem : Prop :=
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
          (LoadFault ExcLoadAccessFault fault_va final_tlb) /\
        bus_txns_step bus data_bus (sys_ram sys) (sys_ram sys) /\
        served_split_fault_chunks_main_memory cs priv tlb va w data_bus fault_va final_tlb.

Theorem scalar_exact_board_served_split_load_access_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_served_split_load_access_fault_admissible i s (board_memory sys) ->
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
      Hsource_fetch & Hsource_bus & Hload & Hdata & Hmain_memory).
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
      (exception_code ExcLoadAccessFault) trap_va in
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
  set (va_high := @add_vec_int 64 va room).
  set (len_low := Z.to_nat room).
  set (len_high := Z.to_nat (width - room)).
  assert (Hlen_low_Z : Z.of_nat len_low = room) by (unfold len_low; apply Z2Nat.id; lia).
  assert (Hlen_high_Z : Z.of_nat len_high = width - room)
    by (unfold len_high; apply Z2Nat.id; lia).
  destruct (scalar_paged_cross_page_load_plan (translation_active cs eff) va w Hpaged Hcross)
    as (_ & _ & Hlow_len & Hhigh_len).
  destruct Hmain_memory as (Hlow_memory & Hhigh_memory).
  destruct (scalar_exact_board_served_split_load_access_fault_policy
    sys h s tlb va w data_bus fault_va final_tlb Hboundary Hpaged Hcross Hload Hdata)
    as [Hlow | (pa_low & mid_tlb & walk_low & reads_low & loaded_low & high_bus & Hdata_trace &
      Hsrc_low & Hwalk_low & Hpma_low & Hchunks_low & Hreads_low & Hallow_low & Hrange_low & Hhigh)].
  - inversion Hlow as [walk Hsrc Hwalk |
        pa walk tlb_data Hsrc Hpma Hwalk |
        pa attrs walk reads fault tlb_data checks Hsrc Hpma Hchunks Hreason Hwalk Hreads];
      try subst fault_va; try subst final_tlb; try subst data_bus.
    + destruct (scalar_exact_board_two_fragment_load_low_fault_from_fetch sys h s (input_step_no i)
        w signed imm rs rd tlb ic room ExcLoadAccessFault txns walk
        fetched t_fetch Hwidth_valid Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
        Hpmm_effective Hroom Hsplit Hpaged Hsrc Hwalk Hepc Hsd (fun _ => Hnonguest)
        (Hvec (exception_code ExcLoadAccessFault)))
        as (final & trace & _ & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
      exact (Hfinish tlb va final trace Hschedule Hrun Hexact).
    + assert (Hdeny : pma_check_range cfg pa room AccLoad false false = None)
        by now rewrite <- Hlen_low_Z.
      destruct (scalar_exact_board_two_fragment_load_low_pma_fault_from_fetch sys h s (input_step_no i)
        w signed imm rs rd tlb ic pa tlb_data room txns walk
        fetched t_fetch Hwidth_valid Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
        Hpmm_effective Hroom Hsplit Hpaged Hsrc Hdeny Hwalk Hepc Hsd (fun _ => Hnonguest)
        (Hvec (exception_code ExcLoadAccessFault)))
        as (final & trace & _ & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
      exact (Hfinish tlb_data va final trace Hschedule Hrun Hexact).
    + pose proof (Hlow_memory pa attrs walk reads fault eq_refl Hsrc Hpma Hchunks eq_refl) as Hmain.
      destruct (scalar_exact_board_served_access_fault_ram_chunk_route sys h s
        pa len_low attrs reads fault Hboundary Hlow_len Hpma Hmain Hchunks Hreads)
        as (Hrange & Hdeny).
      destruct (scalar_exact_board_two_fragment_load_low_pmp_fault_from_fetch sys h s (input_step_no i)
        w signed imm rs rd tlb ic pa fault tlb_data room txns walk
        fetched t_fetch Hwidth_valid Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
        Hpmm_effective Hroom Hsplit Hpaged Hsrc Hrange Hdeny Hwalk Hepc Hsd (fun _ => Hnonguest)
        (Hvec (exception_code ExcLoadAccessFault)))
        as (served_reads & prefix_len & final & trace & _ & _ & _ & _ & Hrun & _
          & [[Hschedule _ _] _] & Hexact).
      exact (Hfinish tlb_data (scalar_fault_address va pa fault) final trace Hschedule Hrun Hexact).
  - assert (Hlow_source : scalar_read_ranges translate_addr_direct cfg cs (hart_priv h) [] tlb
      [(va, len_low)] (walk_low ++ reads_low) (LoadOk loaded_low mid_tlb)).
    { pose proof (@ScalarReadRangesNext translate_addr_direct cfg cs (hart_priv h) []
        tlb va len_low [] walk_low pa_low mid_tlb pma_ram_attrs reads_low loaded_low []
        (LoadOk [] mid_tlb) Hsrc_low Hpma_low (or_intror eq_refl) Hchunks_low
        (@ScalarReadRangesDone translate_addr_direct cfg cs (hart_priv h) [] mid_tlb)) as Hlow.
      cbn beta iota zeta in Hlow. now rewrite !app_nil_r in Hlow. }
    specialize (Hhigh_memory mid_tlb (walk_low ++ reads_low) high_bus loaded_low Hdata_trace Hlow_source).
    inversion Hhigh as [walk_high Hsrc Hwalk |
        pa_high walk_high tlb_data Hsrc Hpma Hwalk |
        pa_high attrs walk_high reads_high fault tlb_data checks Hsrc Hpma Hchunks Hreason Hwalk Hreads];
      try subst fault_va; try subst final_tlb; try subst high_bus.
    + destruct (scalar_exact_board_two_fragment_load_high_fault_from_fetch sys h s (input_step_no i)
        w signed imm rs rd tlb ic pa_low mid_tlb room ExcLoadAccessFault txns walk_low walk_high
        fetched t_fetch Hwidth_valid Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
        Hpmm_effective Hroom Hsplit Hpaged Hsrc_low Hsrc Hwalk_low Hwalk Hallow_low Hrange_low
        Hepc Hsd (fun _ => Hnonguest) (Hvec (exception_code ExcLoadAccessFault)))
        as (served_reads & final & trace & _ & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
      exact (Hfinish mid_tlb va_high final trace Hschedule Hrun Hexact).
    + assert (Hdeny : pma_check_range cfg pa_high (width - room) AccLoad false false = None)
        by now rewrite <- Hlen_high_Z.
      destruct (scalar_exact_board_two_fragment_load_high_pma_fault_from_fetch sys h s (input_step_no i)
        w signed imm rs rd tlb ic pa_low mid_tlb pa_high tlb_data room txns walk_low walk_high
        fetched t_fetch Hwidth_valid Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
        Hpmm_effective Hroom Hsplit Hpaged Hsrc_low Hsrc Hdeny Hwalk_low Hwalk Hallow_low Hrange_low
        Hepc Hsd (fun _ => Hnonguest) (Hvec (exception_code ExcLoadAccessFault)))
        as (served_reads & final & trace & _ & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
      exact (Hfinish tlb_data va_high final trace Hschedule Hrun Hexact).
    + pose proof (Hhigh_memory pa_high attrs walk_high reads_high fault eq_refl
        Hsrc Hpma Hchunks eq_refl) as Hmain.
      destruct (scalar_exact_board_served_access_fault_ram_chunk_route sys h s
        pa_high len_high attrs reads_high fault Hboundary Hhigh_len Hpma Hmain Hchunks Hreads)
        as (Hrange & Hdeny).
      destruct (scalar_exact_board_two_fragment_load_high_pmp_fault_from_fetch sys h s (input_step_no i)
        w signed imm rs rd tlb ic pa_low mid_tlb pa_high fault tlb_data room txns walk_low walk_high
        fetched t_fetch Hwidth_valid Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
        Hpmm_effective Hroom Hsplit Hpaged Hsrc_low Hsrc Hrange Hdeny Hwalk_low Hwalk Hallow_low Hrange_low
        Hepc Hsd (fun _ => Hnonguest) (Hvec (exception_code ExcLoadAccessFault)))
        as (served_low & served_high & prefix_len & final & trace & _ & _ & _ & _ & Hrun & _
          & [[Hschedule _ _] _] & Hexact).
      exact (Hfinish tlb_data (scalar_fault_address va_high pa_high fault) final trace
        Hschedule Hrun Hexact).
Qed.

End Replay.
