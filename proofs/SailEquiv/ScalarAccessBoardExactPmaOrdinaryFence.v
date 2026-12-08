(** * Exact board retirement for a FENCE with matching decoders *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv XRegBridge IrqEquivActive
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge FenceEquiv
  SeqMacroOutcome SeqMacro BoundaryOutcomeAgreement RamChunks BareFetch StoreBuffer
  TryStepSuccess ScalarAccessLoadState ActiveOpImm
  ScalarAccessActiveLoad ScalarAccessRetiredMacro ScalarAccessRetiredState
  ScalarAccessMacroObservation ScalarAccessPmaRangeComposition
  IrqEquivTimerProfile IrqEquivSourceMipBridge SigEquiv ScalarAccessUpdateMip ScalarAccessSampledNoIrq
  IrqEquivUpdateFull SailIrqUpdate MacroSchedule SailBoardInputs
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls
  ScalarAccessBoardSoftwareMip ScalarAccessBoardCachePostlude ScalarAccessBoardPostlude
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessFetchDataFrame ScalarAccessCounterGates ScalarAccessBoardIntWrite ScalarAccessBoardBareFetch PrivEquiv_MretSretMacro
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  PmpEquiv PmpAddressPreservation ScalarAccessBoardInitialBare ICacheBoundary
  ScalarAccessBoardFenceI ScalarAccessBoardFenceRw ScalarAccessBoardDispatchFence
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardClockProfile ScalarAccessBoardClockMisaProfile ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaDispatchStoreProtection.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import LrScEquiv WfiBoundary.

Import ListNotations.
Open Scope Z_scope.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFence ScalarAccessBoardFenceIorw.

Theorem scalar_exact_board_dispatch_fence_with_decoder `{FloatOps}
    word fm pred succ (instruction : ST.instruction)
    (decode_sail : Sail.ext_decode word = ST.returnM instruction)
    (run_sail : forall board state memory, exists trace,
      sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
        (state, memory) Sail.RETIRE_SUCCESS (state, memory) trace)
    sys h s step_no tlb ic txns fetched t_fetch :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_final := set_sbuf (retire_to h_read (bv_add_Z (hart_pc h) 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_exact_board_fetch_match h sampled rom ram txns
    (FetchOk 4 word (Some (I_Fence fm pred succ)) tlb ic)
    (ST.F_Base word) tlb fetched t_fetch ->
  Forall scalar_ram_load_store_success txns ->
  icache_byte_matches_ram ram (hart_icache h) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final) /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram sampled handle mem bus h_read h_final sys_final
    Hboundary Hwait Hnone Hfetch Htrace Hcoherent.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache
    0x80000000 h ram txns 4 word (Some (I_Fence fm pred succ))
    tlb ic ram ltac:(lia) Hcoherent (proj1 Hfetch) (proj1 (proj2 Hfetch)))) as Hcache.
  destruct (ScalarAccessBoardExactPmaFence.scalar_exact_board_fence_retire_from_fetch word
    (I_Fence fm pred succ) instruction decode_sail run_sail sys h s step_no tlb ic ic txns fetched t_fetch
    Hboundary Hwait Hnone Hfetch ltac:(intro Hsource;
      eapply StepUsing_Fence; [exact Hwait|exact Hnone|exact Hsource|right; exact (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary)]) Htrace)
    as (final & trace & Hmain & Hrun & Houtcome & Hclocked & Hexact & Hcontrols).
  exists final, trace.
  exact (conj Hmain (conj Hrun (conj Houtcome (conj Hclocked
    (conj Hexact (conj Hcache Hcontrols)))))).
Qed.
