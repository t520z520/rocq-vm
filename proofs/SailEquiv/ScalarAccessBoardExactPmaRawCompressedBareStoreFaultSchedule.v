(** * Replay actual Bare compressed STORE protection traps at either alignment *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ClockBridge ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessRvcOrdinaryStoreDecode ScalarAccessRvcOrdinaryStoreDecodeInverse
  ScalarAccessBoardExactPmaObservedCompressedTrapFetch
  ScalarAccessBoardExactPmaCompressedStoreBarePhysicalTrap
  ScalarAccessBoardExactPmaCompressedMisalignedBareStoreTrap
  ScalarAccessBoardExactPmaObservedCompressedStoreBarePhysicalTrap
  ScalarAccessBoardExactPmaRawCompressedStoreBarePhysicalTrapSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ObservedCompressedBareStoreFault.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_compressed_bare_store_fault_route h (half : word16) : Prop :=
  let encoding := rvc_ordinary_store_encoding half in
  let w := rvc_store_width encoding in
  let va := bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding)) in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  (exists width rs1 rs2 offset, decode16 half = Some (I_Store width rs1 rs2 offset)) /\
  translation_active cs eff = false /\
  if is_aligned va w then
    (pmp_check (csr_pmp cs) eff va w AccStore = false \/
     pma_check_access cfg va w AccStore false false = None)
  else
    (pma_check_range cfg va (width_bytes_Z w) AccStore false false = None \/
     sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) va (width_bytes w) = true).

Definition scalar_exact_board_observed_compressed_bare_store_fault_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists cause address execution info,
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause address) /\
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting (ST.Step_Execute (execution, info))) /\
      ST.instr_info_compressed info = true /\
      forall half fetch_txns tlb ic,
        ST.instr_info_instbits info = bv_zero_extend 32 half ->
        fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
        bus_txns_step bus fetch_txns (sys_ram sys) (sys_ram sys) ->
        scalar_exact_board_compressed_bare_store_fault_route h half.

Theorem scalar_exact_board_observed_compressed_bare_store_fault_is_framed i s mem :
  scalar_exact_board_observed_compressed_bare_store_fault_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit) sys h waiting final final_mem trace Hmem Hinvariant Hpmm Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (cause & address & execution & info & Hobserve & Htyped & Hcompressed & Hroute).
  subst mem.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  pose proof Hobserve as Hobserve_fixed.
  rewrite Hexit in Hobserve_fixed, Htyped.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    cause address execution info Hinvariant Hfixed Hobserve_fixed Htyped Hcompressed)
    as (_ & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & _).
  pose proof Hmatch as (Hfetch & Hbus & _).
  destruct (Hroute half fetch_txns tlb ic Hbits Hfetch Hbus)
    as ((width & rs1 & rs2 & offset & Hdecode) & Hbare & Hprotection).
  pose proof (rvc_ordinary_store_bits_from_source_decode half width rs1 rs2 offset Hdecode) as Hform.
  set (encoding := rvc_ordinary_store_encoding half).
  set (va := bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding))).
  fold encoding va in Hprotection.
  assert (Hresult : exists target,
    let htrap := apply_trap (set_icache (set_tlb h tlb) ic)
      false (exception_code ExcStoreAccessFault) target in
    let sys' := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys)) in
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation (HTrap false cause address) fetch_txns) htrap (sys_ram sys) /\
    final_mem = board_memory sys /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' htrap final /\
    boundary sys' htrap final /\
    scalar_board_controls_preserved s final).
  { destruct (is_aligned va (rvc_store_width encoding)) eqn:Halign.
    - destruct (scalar_exact_board_aligned_compressed_store_bare_physical_trap_reflects
        initial_ram disk sectors sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
        waiting final final_mem trace cause address Hinvariant Hform (fun _ => Hpmm) Hmatch
        Halign Hbare Hprotection Hfixed Hobserve_fixed)
        as (reported & t_active & Hlabel & _ & _ & _ & _ & _ &
          Hsource & _ & Hmemory & Hclock & Hnext & Hcontrols).
      exists va. rewrite Hlabel.
      exact (conj Hsource (conj Hmemory (conj Hclock (conj Hnext Hcontrols)))).
    - destruct (scalar_exact_board_misaligned_compressed_store_bare_physical_trap_reflects
        initial_ram disk sectors sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
        waiting final final_mem trace cause address Hinvariant Hform (fun _ => Hpmm) Hmatch
        Halign Hbare Hprotection Hfixed Hobserve_fixed)
        as (target & Hlabel & _ & _ & _ & _ & Hsource & _ & Hmemory & Hclock & Hnext & Hcontrols).
      exists target. rewrite Hlabel.
      exact (conj Hsource (conj Hmemory (conj Hclock (conj Hnext Hcontrols)))). }
  destruct Hresult as (target & Hsource & Hmemory & Hclock & Hnext & Hcontrols).
  set (htrap := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code ExcStoreAccessFault) target).
  set (sys' := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  exists sys', htrap, cause, address, fetch_txns. split; [exact Hmemory|].
  constructor; assumption.
Qed.

Theorem scalar_exact_board_observed_compressed_bare_store_fault_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_compressed_bare_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  destruct (scalar_exact_board_observed_compressed_bare_store_fault_is_framed
    i s (board_memory sys) Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hpmm Hrun)
    as (sys' & h' & cause & address & txns & Hmem & Hround).
  exists sys', h', (mkHartMacroObservation (HTrap false cause address) txns).
  exact (conj Hmem Hround).
Qed.

Theorem scalar_exact_board_observed_compressed_bare_store_fault_admits_aligned i s mem :
  scalar_exact_board_observed_compressed_store_bare_physical_trap_input initial_ram disk sectors i s mem ->
  scalar_exact_board_observed_compressed_bare_store_fault_input i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  refine (conj Hexit (conj Htick _)).
  intros sys h waiting final final_mem trace Hmem Hinvariant Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (cause & address & execution & info & Hobserve & Htyped & Hcompressed & Hroute).
  exists cause, address, execution, info.
  refine (conj Hobserve (conj Htyped (conj Hcompressed _))).
  intros half fetch_txns tlb ic Hbits Hfetch Hbus.
  destruct (Hroute half fetch_txns tlb ic Hbits Hfetch Hbus)
    as (Hdecode & Halign & Hbare & Hprotection).
  unfold scalar_exact_board_compressed_bare_store_fault_route.
  cbn beta zeta. rewrite Halign.
  exact (conj Hdecode (conj Hbare Hprotection)).
Qed.

End ObservedCompressedBareStoreFault.
