(** * Get the served raw instruction from the generated trap observation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule MemComposition
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRawRamOutcomeSchedule ScalarAccessBoardExactPmaPagedLoadComputedRoutes
  ScalarAccessBoardExactPmaRawOrdinaryStoreTrap ScalarAccessBoardExactPmaRawBareAlignedLoadTrapControls
  ScalarAccessRawLoadStoreEncoding ScalarAccessActiveFetchInstructionBits.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_paged_load_routes sys h raw tlb (_ : ICacheState) : Prop :=
  let imm := bv_extract 20 12 raw in
  let rs := bv_extract 15 5 raw in
  let rd := bv_extract 7 5 raw in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  bv_extract 0 7 raw = Z_to_bv 7 0x03 /\ bv_unsigned (bv_extract 12 3 raw) <> 7 /\
  translation_active cs (effective_priv cs priv AccLoad) = true /\
  forall w signed,
    decode32 raw = Some (I_Load w signed rd rs (sext64 imm)) ->
    scalar_exact_board_served_paged_load_routes cs priv (sys_ram sys) tlb (scalar_virtual_ranges true va w).

Definition scalar_exact_board_observed_ordinary_store_routes sys h raw tlb ic : Prop :=
  let imm := scalar_raw_store_immediate raw in
  let rs1 := bv_extract 15 5 raw in
  let rs2 := bv_extract 20 5 raw in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  bv_extract 0 7 raw = Z_to_bv 7 0x23 /\ bv_unsigned (bv_extract 12 3 raw) < 4 /\
  forall w,
    decode32 raw = Some (I_Store w rs1 rs2 (sext64 imm)) ->
    scalar_exact_board_served_ordinary_store_trap_routes sys h tlb va w
      (word_to_le_bytes w (read_xreg h rs2)) ic.

Definition scalar_exact_board_observed_bare_aligned_load_routes
    (_ : SysState) h raw (_ : TlbState) (_ : ICacheState) : Prop :=
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let imm := bv_extract 20 12 raw in
  let rs := bv_extract 15 5 raw in
  let rd := bv_extract 7 5 raw in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  bv_extract 0 7 raw = Z_to_bv 7 0x03 /\ bv_unsigned (bv_extract 12 3 raw) <> 7 /\
  translation_active cs eff = false /\
  forall w signed,
    decode32 raw = Some (I_Load w signed rd rs (sext64 imm)) ->
    is_aligned va w = true /\
    (pmp_check (csr_pmp cs) eff va w AccLoad = false \/
     pma_check_access cfg va w AccLoad false false = None).

Section ObservedBaseTrap.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_raw_trap_from_observation_input
    (routes : SysState -> HartState -> word32 -> TlbState -> ICacheState -> Prop) i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists fault_priv context fault_pc info,
      let raw := ST.instr_info_instbits info in
      let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
      ST.instr_info_compressed info = false /\
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      forall fetch_txns tlb ic,
        fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
        bus_txns_step bus fetch_txns (sys_ram sys) (sys_ram sys) ->
        routes sys h raw tlb ic.

Local Lemma scalar_exact_board_raw_trap_recovers_served_input routes i sys h s mem
    waiting final final_mem trace :
  scalar_exact_board_raw_trap_from_observation_input routes i s mem ->
  mem = board_memory sys ->
  boundary sys h s ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem waiting final final_mem trace ->
  exists raw tlb ic fetch_txns cause address,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s mem waiting trace (HTrap false cause address) /\
    routes sys h raw tlb ic.
Proof.
  intros (Hexit & Htick & Hadmit) Hmem Hinvariant Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (fault_priv & context & fault_pc & info & Hcompressed & Htyped & Hroutes).
  subst mem. rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  set (raw := ST.instr_info_instbits info) in *.
  set (trap := ST.ExceptionContext_trap context).
  set (cause := uint (Sail.exceptionType_bits_forwards trap)).
  set (address := Sail.tval (Sail.xtval_exception_value trap (ST.ExceptionContext_excinfo context))).
  assert (Hobserve : sail_macro_observes_hart_outcome handle (input_step_no i) false
    s (board_memory sys) waiting trace (HTrap false cause address)).
  { eexists. split; [exact Htyped|reflexivity]. }
  destruct (scalar_exact_board_reachable_observed_base_trap_fetch_matches initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace cause address fault_priv context fault_pc
    info raw Hinvariant Hrun Hobserve Htyped Hcompressed eq_refl)
    as (_ & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & _).
  destruct Hmatching as (Hfetch & Hbus & _).
  exists raw, tlb, ic, fetch_txns, cause, address.
  split; [exact Hfetch|]. split; [exact Hbus|]. split; [now rewrite Hexit|].
  exact (Hroutes fetch_txns tlb ic Hfetch Hbus).
Qed.

Theorem scalar_exact_board_observed_paged_load_from_step_is_framed i s mem :
  scalar_exact_board_raw_trap_from_observation_input scalar_exact_board_observed_paged_load_routes i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intro Hinput.
  apply scalar_exact_board_observed_raw_paged_load_trap_from_computed_routes_is_framed.
  pose proof Hinput as (Hexit & Htick & _).
  split; [exact Hexit|]. split; [exact Htick|].
  intros sys h waiting final final_mem trace Hmem Hinvariant Hrun.
  destruct (scalar_exact_board_raw_trap_recovers_served_input _ i sys h s mem waiting final final_mem
    trace Hinput Hmem Hinvariant Hrun)
    as (raw & tlb & ic & fetch_txns & cause & address & Hfetch & Hbus & Hobserve & Hop & Hwidth & Hpaged & Hroute).
  exists raw, tlb, ic, fetch_txns, cause, address.
  exact (conj Hfetch (conj Hbus (conj Hop (conj Hwidth (conj Hpaged (conj Hobserve Hroute)))))).
Qed.

Theorem scalar_exact_board_observed_ordinary_store_from_step_is_framed i s mem :
  scalar_exact_board_raw_trap_from_observation_input scalar_exact_board_observed_ordinary_store_routes i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intro Hinput.
  apply scalar_exact_board_observed_raw_ordinary_store_trap_is_framed.
  pose proof Hinput as (Hexit & Htick & _).
  split; [exact Hexit|]. split; [exact Htick|].
  intros sys h waiting final final_mem trace Hmem Hinvariant Hrun.
  destruct (scalar_exact_board_raw_trap_recovers_served_input _ i sys h s mem waiting final final_mem
    trace Hinput Hmem Hinvariant Hrun)
    as (raw & tlb & ic & fetch_txns & cause & address & Hfetch & Hbus & Hobserve & Hop & Hwidth & Hroute).
  exists raw, tlb, ic, fetch_txns, cause, address.
  exact (conj Hfetch (conj Hbus (conj Hop (conj Hwidth (conj Hobserve Hroute))))).
Qed.

Theorem scalar_exact_board_observed_bare_aligned_load_from_step_is_framed i s mem :
  scalar_exact_board_raw_trap_from_observation_input scalar_exact_board_observed_bare_aligned_load_routes i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intro Hinput.
  apply scalar_exact_board_observed_raw_bare_aligned_load_trap_with_controls_is_framed.
  pose proof Hinput as (Hexit & Htick & _).
  split; [exact Hexit|]. split; [exact Htick|].
  intros sys h waiting final final_mem trace Hmem Hinvariant Hrun.
  destruct (scalar_exact_board_raw_trap_recovers_served_input _ i sys h s mem waiting final final_mem
    trace Hinput Hmem Hinvariant Hrun)
    as (raw & tlb & ic & fetch_txns & cause & address & Hfetch & Hbus & Hobserve & Hop & Hwidth & Hbare & Hroute).
  exists raw, tlb, ic, fetch_txns, cause, address.
  exact (conj Hfetch (conj Hbus (conj Hop (conj Hwidth (conj Hbare (conj Hobserve Hroute)))))).
Qed.

End ObservedBaseTrap.
