(** * Derive paged LOAD trap geometry from the source range plan *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus SailScalarPhysicalBus
  SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule MemComposition
  ScalarAccessGeometry ScalarAccessSourceGeometry ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRawRamOutcomeSchedule ScalarAccessBoardExactPmaRawPagedLoadTrapOutcomeSchedule
  ScalarAccessBoardExactPmaPagedLoadTrapWithControlsSchedule ScalarAccessBoardExactPmaObservedActive.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Fixpoint scalar_exact_board_served_paged_load_routes cs priv ram tlb
    (ranges : list (vaddr * nat)) : Prop :=
  match ranges with
  | [] => True
  | (va, len) :: rest =>
      scalar_exact_board_served_load_fragment_route cs priv ram tlb va (Z.of_nat len) /\
      forall data_txns bytes next_tlb,
        scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)]
          data_txns (LoadOk bytes next_tlb) ->
        bus_txns_step bus data_txns ram ram ->
        scalar_exact_board_served_paged_load_routes cs priv ram next_tlb rest
  end.

Theorem scalar_exact_board_served_paged_load_routes_resolve_geometry cs priv ram tlb va w :
  let width := width_bytes_Z w in
  scalar_exact_board_served_paged_load_routes cs priv ram tlb (scalar_virtual_ranges true va w) ->
  (((is_aligned va w = true \/
     (is_aligned va w = false /\ scalar_virtual_ranges true va w = [(va, width_bytes w)])) /\
    scalar_exact_board_served_load_fragment_route cs priv ram tlb va width) \/
   exists first,
    let second := width - first in
    let va_high := @add_vec_int 64 va first in
    let lo := Z.to_nat first in
    0 < first < width /\
    @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) /\
    scalar_exact_board_served_load_fragment_route cs priv ram tlb va first /\
    (forall pa_low mid_tlb walk_low reads_low,
      translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) ->
      scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, lo)]
        (walk_low ++ reads_low) (LoadOk (mem_read_bytes ram pa_low lo) mid_tlb) ->
      bus_txns_step bus (walk_low ++ reads_low) ram ram ->
      scalar_exact_board_served_load_fragment_route cs priv ram mid_tlb va_high second)).
Proof.
  intros width Hroutes.
  assert (Hwidth : 1 <= width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  set (first := scalar_first_page_bytes (bv_unsigned va) width).
  assert (Hfirst : 0 < first).
  { unfold first, scalar_first_page_bytes.
    pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
  pose proof (sail_scalar_page_split va width Hwidth) as Hsplit.
  change (@Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first)) in Hsplit.
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hresolved).
  fold width in Hcomputed. rewrite Hsplit in Hcomputed. inversion Hcomputed; subst a b.
  change (scalar_virtual_ranges true va w =
    if 0 <? width - first then [(va, Z.to_nat first); (@add_vec_int 64 va first, Z.to_nat (width - first))]
    else [(va, width_bytes w)]) in Hresolved.
  destruct (0 <? width - first) eqn:Hparts.
  - apply Z.ltb_lt in Hparts.
    rewrite Hresolved in Hroutes.
    cbn [scalar_exact_board_served_paged_load_routes] in Hroutes.
    destruct Hroutes as (Hfirst_route & Hrest).
    right. exists first. split; [lia|]. split; [exact Hsplit|]. split.
    + rewrite Z2Nat.id in Hfirst_route by lia. exact Hfirst_route.
    + intros pa_low mid_tlb walk_low reads_low _ Hload Hbus.
      pose proof (proj1 (Hrest (walk_low ++ reads_low) (mem_read_bytes ram pa_low (Z.to_nat first))
        mid_tlb Hload Hbus)) as Hhigh.
      rewrite Z2Nat.id in Hhigh by lia. exact Hhigh.
  - rewrite Hresolved in Hroutes.
    cbn [scalar_exact_board_served_paged_load_routes] in Hroutes.
    left. split.
    + destruct (is_aligned va w); [now left|right; exact (conj eq_refl Hresolved)].
    + exact (proj1 Hroutes).
Qed.

Section ComputedPagedLoadRoutes.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_raw_paged_load_trap_from_computed_routes_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists raw tlb ic fetch_txns cause address,
      let imm := bv_extract 20 12 raw in
      let rs := bv_extract 15 5 raw in
      let rd := bv_extract 7 5 raw in
      let cs := hart_csr h in
      let priv := hart_priv h in
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      let ram := sys_ram sys in
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step bus fetch_txns ram ram /\
      bv_extract 0 7 raw = Z_to_bv 7 0x03 /\ bv_unsigned (bv_extract 12 3 raw) <> 7 /\
      translation_active cs (effective_priv cs priv AccLoad) = true /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause address) /\
      forall w signed,
        decode32 raw = Some (I_Load w signed rd rs (sext64 imm)) ->
        scalar_exact_board_served_paged_load_routes cs priv ram tlb (scalar_virtual_ranges true va w).

Theorem scalar_exact_board_raw_paged_load_computed_routes_implies_controls_input i s mem :
  scalar_exact_board_observed_raw_paged_load_trap_from_computed_routes_input i s mem ->
  scalar_exact_board_observed_raw_paged_load_trap_with_controls_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  split; [exact Hexit|]. split; [exact Htick|].
  intros sys h waiting final final_mem trace Hmem Hinvariant Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (raw & tlb & ic & fetch_txns & cause & address & Hfetch & Hbus & Hop & Hsupported &
      Hactive & Hobserve & Hroutes).
  assert (Hwait : hart_wait h = false).
  { pose proof Hinvariant as (_ & _ & Hboundary).
    subst mem. rewrite Hexit, Htick in Hrun. rewrite Hexit in Hobserve.
    exact (scalar_exact_board_synchronous_trap_starts_active 0x80000000 sys h s
      (input_step_no i) waiting final final_mem trace cause address Hboundary Hrun Hobserve). }
  exists raw, tlb, ic, fetch_txns, cause, address.
  cbn beta zeta. repeat split; try assumption.
  intros w signed Hdecode.
  apply scalar_exact_board_served_paged_load_routes_resolve_geometry.
  exact (Hroutes w signed Hdecode).
Qed.

Theorem scalar_exact_board_observed_raw_paged_load_trap_from_computed_routes_is_framed i s mem :
  scalar_exact_board_observed_raw_paged_load_trap_from_computed_routes_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros Hinput.
  apply scalar_exact_board_observed_raw_paged_load_trap_with_controls_is_framed.
  now apply scalar_exact_board_raw_paged_load_computed_routes_implies_controls_input.
Qed.
End ComputedPagedLoadRoutes.
