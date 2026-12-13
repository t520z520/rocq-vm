(** * Recover a raw RAM retirement's served fetch from its actual observation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  ClockBridge IrqEquivUpdateFull ScalarAccessRawLoadStoreEncoding
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaReachableStoreReflect ScalarAccessBoardExactPmaReachableLoadReflect
  ScalarAccessBoardExactPmaRawKnownRamRound ScalarAccessBoardExactPmaRawCompatibleRamSchedule
  ScalarAccessBoardExactPmaRetiredBaseFetch.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_raw_compatible_ram_retirement_routes `{FloatOps} sys h s raw txns tlb ic : Prop :=
  let ram := sys_ram sys in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let funct3 := bv_unsigned (bv_extract 12 3 raw) in
  let rs := bv_extract 15 5 raw in
  let load_imm := bv_extract 20 12 raw in
  let rd := bv_extract 7 5 raw in
  let store_imm := scalar_raw_store_immediate raw in
  let rs2 := bv_extract 20 5 raw in
  (bv_extract 0 7 raw = Z_to_bv 7 0x03 /\ funct3 <> 7 /\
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
      scalar_exact_board_ram_store_icache_compatible sys h w store_imm rs rs2)).

Section ObservedRawRamRetirement.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_raw_compatible_ram_retirement_from_observation_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s mem waiting trace HRetired /\
    exists info,
      let raw := ST.instr_info_instbits info in
      let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
      ST.instr_info_compressed info = false /\
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      forall txns tlb ic,
        fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
        bus_txns_step bus txns (sys_ram sys) (sys_ram sys) ->
        scalar_exact_board_raw_compatible_ram_retirement_routes sys h s raw txns tlb ic.

Theorem scalar_exact_board_observed_retirement_implies_raw_compatible_ram_input i s mem :
  scalar_exact_board_raw_compatible_ram_retirement_from_observation_input i s mem ->
  scalar_exact_board_raw_compatible_ram_schedule_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit) sys h waiting final final_mem trace Hmem Hinvariant Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (Hretired & info & Hcompressed & Htyped & Hroutes).
  subst mem. rewrite Hexit, Htick in Hrun. rewrite Hexit in Hretired, Htyped.
  set (raw := ST.instr_info_instbits info) in *.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info raw Hinvariant Hrun Hretired Htyped
    Hcompressed eq_refl) as (_ & txns & tlb & ic & fetched & t_fetch & Hmatching & _).
  destruct Hmatching as (Hfetch & Hbus & _).
  split; [exact Hexit|]. split; [intro tick_waiting; now rewrite Htick|]. split; [exact Hretired|].
  exists txns, raw, tlb, ic. split; [exact Hfetch|]. split; [exact Hbus|].
  exact (Hroutes txns tlb ic Hfetch Hbus).
Qed.

End ObservedRawRamRetirement.
