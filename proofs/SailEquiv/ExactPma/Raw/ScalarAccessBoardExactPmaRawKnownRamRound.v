(** * Cover a served ordinary RAM instruction by its raw opcode and width *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull
  SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  ScalarAccessRawLoadStoreEncoding ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaReachableLoadReflect ScalarAccessBoardExactPmaReachableStoreReflect
  ScalarAccessBoardExactPmaObservedRamRound ScalarAccessBoardExactPmaKnownRamRound.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

(** Provide only the data route of the supported decoded operation. The
    source fetch supplies the raw word, and the raw fields select the
    corresponding base LOAD or STORE. *)
Definition scalar_exact_board_raw_known_ram_round_covered_with_cache_policy `{FloatOps}
    (policy : scalar_exact_board_ram_store_cache_policy) i sys h s waiting trace : Prop :=
  let ram := sys_ram sys in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\ macro_ticks_once i /\
  sail_macro_observes_hart_outcome handle (input_step_no i) false s
    (mkSailPhysicalMemory (sys_rom sys) ram) waiting trace HRetired /\
  exists txns raw tlb ic,
    let funct3 := bv_unsigned (bv_extract 12 3 raw) in
    let rs := bv_extract 15 5 raw in
    let load_imm := bv_extract 20 12 raw in
    let rd := bv_extract 7 5 raw in
    let store_imm := scalar_raw_store_immediate raw in
    let rs2 := bv_extract 20 5 raw in
    fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step bus txns ram ram /\
    ((bv_extract 0 7 raw = Z_to_bv 7 0x03 /\ funct3 <> 7 /\
      (forall w signed,
        decode32 raw = Some (I_Load w signed rd rs (sext64 load_imm)) ->
        forall fetched t_fetch,
          scalar_exact_board_fetch_match h sampled (sys_rom sys) ram txns
            (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
          scalar_exact_board_ram_load_route sys h w signed load_imm rs rd fetched)) \/
     (bv_extract 0 7 raw = Z_to_bv 7 0x23 /\ funct3 < 4 /\
      (forall w,
        decode32 raw = Some (I_Store w rs rs2 (sext64 store_imm)) ->
        scalar_exact_board_ram_store_route sys h w store_imm rs rs2 /\
        policy sys h w store_imm rs rs2))).

Definition scalar_exact_board_raw_known_ram_round_covered `{FloatOps} i sys h s waiting trace : Prop :=
  scalar_exact_board_raw_known_ram_round_covered_with_cache_policy scalar_exact_board_ram_store_icache_disjoint i sys h s waiting trace.

Theorem scalar_exact_board_known_ram_round_covered_from_raw_with_cache_policy `{FloatOps}
    (policy : scalar_exact_board_ram_store_cache_policy) i sys h s waiting trace :
  scalar_exact_board_raw_known_ram_round_covered_with_cache_policy policy i sys h s waiting trace ->
  scalar_exact_board_known_ram_round_covered_with_cache_policy policy i sys h s waiting trace.
Proof.
  intros (Hexit & Htick & Hretired & txns & raw & tlb & ic & Hfetch & Hbus & Hcases).
  split; [exact Hexit|]. split; [exact Htick|]. split; [exact Hretired|].
  exists txns, raw, tlb, ic. split; [exact Hfetch|]. split; [exact Hbus|].
  destruct Hcases as [(Hop & Hsupported & Hdata) | (Hop & Hsupported & Hdata)].
  - left.
    destruct (scalar_raw_load_candidate raw Hop Hsupported) as (w & signed & Hwidth & Hraw & Hdecode).
    exists w, signed, (bv_extract 20 12 raw), (bv_extract 15 5 raw), (bv_extract 7 5 raw).
    exact (conj Hwidth (conj Hraw (Hdata w signed Hdecode))).
  - right.
    destruct (scalar_raw_store_candidate raw Hop Hsupported) as (w & Hraw & Hdecode).
    exists w, (scalar_raw_store_immediate raw), (bv_extract 15 5 raw), (bv_extract 20 5 raw).
    exact (conj Hraw (Hdata w Hdecode)).
Qed.

Theorem scalar_exact_board_known_ram_round_covered_from_raw `{FloatOps} i sys h s waiting trace :
  scalar_exact_board_raw_known_ram_round_covered i sys h s waiting trace ->
  scalar_exact_board_known_ram_round_covered i sys h s waiting trace.
Proof.
  exact (scalar_exact_board_known_ram_round_covered_from_raw_with_cache_policy
    scalar_exact_board_ram_store_icache_disjoint i sys h s waiting trace).
Qed.

Corollary scalar_exact_board_observed_ram_round_covered_from_raw `{FloatOps}
    initial_ram disk sectors i sys h s waiting trace :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_raw_known_ram_round_covered i sys h s waiting trace ->
  scalar_exact_board_observed_ram_round_covered i sys h s waiting trace.
Proof.
  intros Hinvariant Hraw.
  exact (scalar_exact_board_covered_ram_round_from_source_fetch initial_ram disk sectors
    i sys h s waiting trace Hinvariant
    (scalar_exact_board_known_ram_round_covered_from_raw i sys h s waiting trace Hraw)).
Qed.
