(** * Frame a Bare misaligned LOAD PMA trap from the generated observation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule MemComposition
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessRawLoadStoreEncoding ScalarAccessActiveFetchInstructionBits
  ScalarAccessBoardExactPmaReachableBareMisalignedLoadProtection
  ScalarAccessBoardExactPmaReachableBareMisalignedLoadProtectionControls.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section RawBareMisalignedLoadTrap.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_bare_misaligned_load_trap_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists fault_priv context fault_pc info,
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
      sail_exception_outcome context = HTrap false (exception_code ExcLoadAccessFault) va /\
      forall w signed,
        decode32 raw = Some (I_Load w signed rd rs (sext64 imm)) ->
        is_aligned va w = false /\ pma_check_range cfg va (width_bytes_Z w) AccLoad false false = None.

Theorem scalar_exact_board_observed_bare_misaligned_load_trap_is_framed i s mem :
  scalar_exact_board_observed_bare_misaligned_load_trap_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit) sys h waiting final final_mem trace Hmem Hinvariant Hpmm Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (fault_priv & context & fault_pc & info & Hwaiting & Hcompressed & Htyped &
      Hop & Hsupported & Hbare & Hlabel & Hpolicy).
  subst mem waiting. rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  set (raw := ST.instr_info_instbits info) in *.
  set (imm := bv_extract 20 12 raw) in *.
  set (rs := bv_extract 15 5 raw) in *.
  set (rd := bv_extract 7 5 raw) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  assert (Hobserve : sail_macro_observes_hart_outcome handle (input_step_no i) false
    s (board_memory sys) false trace (HTrap false (exception_code ExcLoadAccessFault) va)).
  { eexists. split; [exact Htyped|].
    change (Some (sail_exception_outcome context) =
      Some (HTrap false (exception_code ExcLoadAccessFault) va)).
    now rewrite Hlabel. }
  destruct (scalar_exact_board_reachable_observed_base_trap_fetch_matches initial_ram disk sectors
    sys h s (input_step_no i) false final final_mem trace (exception_code ExcLoadAccessFault) va
    fault_priv context fault_pc info raw Hinvariant Hrun Hobserve Htyped Hcompressed eq_refl)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & _).
  destruct (scalar_raw_load_candidate raw Hop Hsupported) as (w & signed & Hwidth & Hencoded & Hdecode).
  destruct (Hpolicy w signed Hdecode) as (Hmisaligned & Hpma).
  change (raw = encode_load w signed imm rs rd) in Hencoded.
  rewrite Hencoded in Hmatching.
  pose proof (scalar_exact_board_reachable_bare_misaligned_load_pma_controls_from_source_fetch
    initial_ram disk sectors sys h s (input_step_no i) w signed imm rs rd tlb ic fetch_txns fetched t_fetch
    final final_mem trace Hinvariant Hwait Hwidth Hmatching Hpmm Hmisaligned Hbare Hpma Hrun
    Hobserve) as Hcontrols.
  destruct (scalar_exact_board_reachable_bare_misaligned_load_protection_from_source_fetch
    initial_ram disk sectors sys h s (input_step_no i) w signed imm rs rd tlb ic fetch_txns fetched t_fetch
    final final_mem trace Hinvariant Hwait Hwidth Hmatching Hpmm Hmisaligned Hbare Hpma Hrun Hobserve)
    as (data_txns & expected & expected_trace & sys' & trapped & reads & _ & Hsource & _ & _ &
      Hclock & _ & _ & Hend & Hactual_mem & _ & Hnext & _).
  rewrite <- Hend in Hclock, Hnext.
  pose proof Hclock as [[_ Hpaired _] _].
  destruct Hpaired as (other_wait & other_trace & Hpaired).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hpaired)
    as (_ & _ & Hmemory & _).
  change (final_mem = board_memory sys') in Hmemory.
  change (final_mem = board_memory sys) in Hactual_mem.
  assert (Hram : sys_ram sys = sys_ram sys').
  { pose proof (eq_trans (eq_sym Hactual_mem) Hmemory) as Hphysical.
    exact (f_equal sail_main_ram Hphysical). }
  exists sys', trapped, (exception_code ExcLoadAccessFault), va, (fetch_txns ++ data_txns).
  split; [exact Hmemory|]. constructor.
  - now rewrite <- Hram.
  - now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.

End RawBareMisalignedLoadTrap.
