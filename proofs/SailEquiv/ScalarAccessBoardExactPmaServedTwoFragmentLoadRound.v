(** * Replay a sampled cross-page LOAD from its served source result *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull MacroSchedule
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessMisalignedRam ScalarAccessReadRangeSource RamChunks
  ScalarAccessBoardExactPmaRamRange ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaTwoFragmentRamLoadRound ScalarAccessBoardExactPmaServedTwoFragmentLoad.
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

Definition scalar_exact_board_served_two_fragment_load_admissible i s mem : Prop :=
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
    forall sys h txns tlb ic,
      related sys h s ->
      mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      bus_txns_step bus txns (sys_ram sys) (sys_ram sys) ->
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccLoad in
      let va := bv_add (read_xreg h rs) delta in
      let width := width_bytes_Z w in
      let room := 4096 - bv_unsigned va mod 4096 in
      translation_active cs eff = true /\
      room < width /\
      exists data_bus bytes final_tlb,
        load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_bus
          (LoadOk bytes final_tlb) /\
        bus_txns_step bus data_bus (sys_ram sys) (sys_ram sys).

Lemma scalar_exact_board_served_two_fragment_load_has_route i s mem :
  scalar_exact_board_served_two_fragment_load_admissible i s mem ->
  scalar_exact_board_two_fragment_load_admissible initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hactive & Hdispatch & raw & w & signed & rd & rs & delta &
    fetched & trace & Hfetch & Hdecode & Hserved).
  refine (conj Hexit (conj Htick (conj Hactive (conj Hdispatch _)))).
  exists raw, w, signed, rd, rs, delta, fetched, trace.
  split; [exact Hfetch|]. split; [exact Hdecode|].
  intros sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus cs priv eff va width room va_high len_low len_high.
  pose proof Hrelated as (_ & _ & Hboundary).
  destruct (Hserved sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus)
    as (Hpaged & Hcross & data_bus & bytes & final_tlb & Hload & Hdata).
  refine (conj _ (conj Hpaged (conj Hcross _))).
  - intro Hmachine. change (translation_active cs eff = true) in Hpaged.
    rewrite Hmachine in Hpaged. discriminate.
  - destruct (scalar_exact_board_served_two_fragment_load_policy sys h s tlb va w data_bus bytes final_tlb
      Hboundary Hpaged Hcross Hload Hdata)
      as (pa_low & mid_tlb & walk_low & pa_high & walk_high & Hroute).
    exists pa_low, mid_tlb, walk_low, pa_high, final_tlb, walk_high. exact Hroute.
Qed.

Lemma scalar_exact_board_two_fragment_load_route_is_served i s mem :
  scalar_exact_board_two_fragment_load_admissible initial_ram disk sectors i s mem ->
  scalar_exact_board_served_two_fragment_load_admissible i s mem.
Proof.
  intros (Hexit & Htick & Hactive & Hdispatch & raw & w & signed & rd & rs & delta &
    fetched & trace & Hfetch & Hdecode & Hpolicy).
  refine (conj Hexit (conj Htick (conj Hactive (conj Hdispatch _)))).
  exists raw, w, signed, rd, rs, delta, fetched, trace.
  split; [exact Hfetch|]. split; [exact Hdecode|].
  intros sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus cs priv eff va width room.
  pose proof Hrelated as (_ & _ & Hboundary).
  destruct (Hpolicy sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus)
    as (_ & Hpaged & Hcross & pa_low & mid_tlb & walk_low & pa_high & final_tlb & walk_high &
      Htrans_low & Htrans_high & Hwalk_low & Hwalk_high & Hallow_low & Hallow_high & Hrange_low & Hrange_high).
  refine (conj Hpaged (conj Hcross _)).
  change (translation_active cs eff = true) in Hpaged.
  change (room < width) in Hcross.
  destruct (scalar_paged_cross_page_load_plan (translation_active cs eff) va w Hpaged Hcross)
    as (Hmisalign & Hranges & Hlen_low & Hlen_high).
  set (len_low := Z.to_nat room).
  set (len_high := Z.to_nat (width - room)).
  set (va_high := @add_vec_int 64 va room).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hcontrols.
  pose proof (scalar_exact_board_sv39_pma _ _ Hcontrols) as Htable.
  destruct (scalar_exact_board_ram_range_permissions 0x80000000 s pa_low len_low false
    Hsize Hlen_low Hrange_low Htable) as (Hpma_low & _ & Hwrap_low & _).
  destruct (scalar_exact_board_ram_range_permissions 0x80000000 s pa_high len_high false
    Hsize Hlen_high Hrange_high Htable) as (Hpma_high & _ & Hwrap_high & _).
  unfold sail_physical_byte_range in Hrange_low, Hrange_high.
  apply bool_decide_eq_true_1 in Hrange_low as [Hlo_low Hhi_low].
  apply bool_decide_eq_true_1 in Hrange_high as [Hlo_high Hhi_high].
  destruct (scalar_ram_read_range_success (vb_ram_base board) (vb_ram_size board)
    translate_addr_direct cfg cs priv mid_tlb (sys_ram sys) va_high pa_high len_high final_tlb
    pma_ram_attrs walk_high Htrans_high Hpma_high eq_refl Hallow_high Hlo_high Hhi_high Hwrap_high)
    as (reads_high & Hhigh & _ & Hreads_high).
  destruct (scalar_ram_read_range_prepend (vb_ram_base board) (vb_ram_size board)
    translate_addr_direct cfg cs priv tlb (sys_ram sys) va pa_low len_low mid_tlb pma_ram_attrs
    walk_low [(va_high, len_high)] (walk_high ++ reads_high) _ Htrans_low Hpma_low eq_refl
    Hallow_low Hlo_low Hhi_low Hwrap_low Hhigh) as (reads_low & Hboth & _ & Hreads_low).
  set (data_bus := walk_low ++ reads_low ++ walk_high ++ reads_high).
  set (bytes := mem_read_bytes (sys_ram sys) pa_low len_low ++
    mem_read_bytes (sys_ram sys) pa_high len_high).
  exists data_bus, bytes, final_tlb. split.
  - apply (proj2 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
      tlb va w _ _ eq_refl Hmisalign)).
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) data_bus (LoadOk bytes final_tlb)).
    rewrite Hranges. exact Hboth.
  - unfold bus, data_bus.
    eapply bus_txns_step_append; [exact Hwalk_low|].
    eapply bus_txns_step_append; [exact Hreads_low|].
    eapply bus_txns_step_append; [exact Hwalk_high|exact Hreads_high].
Qed.

Theorem scalar_exact_board_served_two_fragment_load_round i sys h s :
  related sys h s ->
  scalar_exact_board_served_two_fragment_load_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated Hserved.
  apply (scalar_exact_board_two_fragment_load_round initial_ram disk sectors i sys h s Hrelated).
  now apply scalar_exact_board_served_two_fragment_load_has_route.
Qed.

End Replay.
