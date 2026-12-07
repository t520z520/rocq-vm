(** * Frame a Bare misaligned LOAD PMP trap from the generated observation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SailRunDeterminism SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule MemComposition ScalarAccessRawLoadStoreEncoding
  ScalarAccessActiveFetchInstructionBits ScalarAccessBoardExactPmaReachableBareMisalignedLoadPmpRound.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section RawBareMisalignedLoadPmpTrap.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_bare_misaligned_load_pmp_trap_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists fault_priv context fault_pc info fault,
      let raw := ST.instr_info_instbits info in
      let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
      let imm := bv_extract 20 12 raw in
      let rs := bv_extract 15 5 raw in
      let rd := bv_extract 7 5 raw in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccLoad in
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      waiting = false /\
      ST.instr_info_compressed info = false /\
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      bv_extract 0 7 raw = Z_to_bv 7 0x03 /\ bv_unsigned (bv_extract 12 3 raw) <> 7 /\
      translation_active cs eff = false /\
      sail_exception_outcome context = HTrap false (exception_code ExcLoadAccessFault) fault /\
      forall w signed,
        decode32 raw = Some (I_Load w signed rd rs (sext64 imm)) ->
        is_aligned va w = false /\
        sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) va (width_bytes w) = true /\
        scalar_first_denied (scalar_physical_checks cs eff AccLoad va (width_bytes w) pma_ram_attrs) = Some fault.

Theorem scalar_exact_board_observed_bare_misaligned_load_pmp_trap_is_framed i s mem :
  scalar_exact_board_observed_bare_misaligned_load_pmp_trap_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit) sys h waiting final final_mem trace Hmem Hinvariant Hpmm Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (fault_priv & context & fault_pc & info & fault & Hwaiting & Hcompressed & Htyped &
      Hop & Hsupported & Hbare & Hlabel & Hpolicy).
  subst mem waiting. rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  set (raw := ST.instr_info_instbits info) in *.
  set (imm := bv_extract 20 12 raw) in *.
  set (rs := bv_extract 15 5 raw) in *.
  set (rd := bv_extract 7 5 raw) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  assert (Hobserve : sail_macro_observes_hart_outcome handle (input_step_no i) false
    s (board_memory sys) false trace (HTrap false (exception_code ExcLoadAccessFault) fault)).
  { eexists. split; [exact Htyped|].
    change (Some (sail_exception_outcome context) =
      Some (HTrap false (exception_code ExcLoadAccessFault) fault)).
    now rewrite Hlabel. }
  destruct (scalar_exact_board_reachable_observed_base_trap_fetch_matches initial_ram disk sectors
    sys h s (input_step_no i) false final final_mem trace (exception_code ExcLoadAccessFault) fault
    fault_priv context fault_pc info raw Hinvariant Hrun Hobserve Htyped Hcompressed eq_refl)
    as (Hwait & fetch_bus & tlb & ic & fetched & t_fetch & Hmatching & _).
  destruct (scalar_raw_load_candidate raw Hop Hsupported) as (w & signed & Hwidth & Hencoded & Hdecode).
  destruct (Hpolicy w signed Hdecode) as (Hmisaligned & Hrange & Hdenied).
  change (raw = encode_load w signed imm rs rd) in Hencoded.
  rewrite Hencoded in Hmatching.
  destruct (scalar_exact_board_reachable_bare_misaligned_load_pmp_round_from_source_fetch
    initial_ram disk sectors sys h s (input_step_no i) w signed imm rs rd tlb ic fetch_bus fetched t_fetch
    fault final final_mem trace Hinvariant Hwait Hwidth Hmatching Hpmm Hmisaligned Hbare Hrange Hdenied
    Hrun Hobserve)
    as (data_bus & expected & expected_trace & sys' & trapped & reads & prefix_len & Hdata_ok
      & Hsource & Hsail & Hobserved & Hclock & Hboundary' & Hload & Hreads_bus & Hreads_ok
      & Hbytes & Hprefix & Hend & Hactual_mem & Hactual_trace & Hnext & Hcontrols).
  assert (Hrom : sys_rom sys' = sys_rom sys).
  { destruct Hclock as [Hexecution _].
    destruct Hexecution as [_ Hclock_sail _].
    destruct Hclock_sail as [waiting0 [trace0 Hclock_sail]].
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsail Hclock_sail)
      as (_ & _ & Hmemory_eq & _).
    injection Hmemory_eq. intros Hram_eq Hrom_eq. congruence. }
  assert (Hram : sys_ram sys' = sys_ram sys).
  { destruct Hclock as [Hexecution _].
    destruct Hexecution as [_ Hclock_sail _].
    destruct Hclock_sail as [waiting0 [trace0 Hclock_sail]].
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsail Hclock_sail)
      as (_ & _ & Hmemory_eq & _).
    injection Hmemory_eq. intros Hram_eq Hrom_eq. congruence. }
  assert (Hmemory : final_mem = board_memory sys').
  { rewrite Hactual_mem. unfold board_memory. f_equal; [symmetry; exact Hrom|symmetry; exact Hram]. }
  exists sys', trapped, (exception_code ExcLoadAccessFault), fault, (fetch_bus ++ data_bus).
  split; [exact Hmemory|].
  constructor.
  - rewrite Hram. exact Hsource.
  - rewrite Hexit, Hactual_trace. exact Hobserved.
  - rewrite Hend. exact Hclock.
  - rewrite Hend. exact Hnext.
  - rewrite Hend. exact Hcontrols.
Qed.

End RawBareMisalignedLoadPmpTrap.
