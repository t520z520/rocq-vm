(** * Close a reachable singleton STORE translation trap from its source fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailPostlude HartStateEquiv PmpEquiv PCBridge ClockBridge
  IrqEquivUpdateFull SeqMacroOutcome BoundaryOutcomeAgreement MemComposition
  PrivEquiv_MretSretMacro FenceEquiv ScalarAccessDirectTranslationCache ScalarAccessPointerMask
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessBoardCachePostlude
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaReachableStoreErrorFromFetch
  ScalarAccessBoardExactPmaObservedStoreTrapEndpoints ScalarAccessBoardExactPmaRamRoundInvariant
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reachable_singleton_store_translation_trap `{FloatOps}
    initial_ram disk sectors sys h s step_no w (imm : bv 12) rs1 rs2
    fetch_txns tlb ic waiting final final_mem trace cause trap_address :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let raw := encode_store w imm rs1 rs2 in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  scalar_pmm_disabled s PrivM ->
  fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus fetch_txns ram ram ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  (exists walked trapped sys',
    final_mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ walked)) trapped (sys_ram sys') /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' trapped final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' trapped final /\
    scalar_board_controls_preserved s final) \/
  (exists fetched pa pbmt translated t_translate,
    let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
      (entry, mem) (Values.Ok (pa, pbmt, tt)) translated t_translate).
Proof.
  intros board cfg handle rom ram mem bus raw cs eff va Hinvariant Hwait Hmachine
    Hsource_fetch Hfetch_bus Hplan Hrun Htrap.
  pose proof Hinvariant as (Hreach & _ & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no waiting final
    final_mem trace cause trap_address Hboundary Hwait Hrun Htrap) as Hnone.
  destruct (scalar_exact_board_reachable_store_virtual_error_from_source_fetch initial_ram disk sectors
    sys h s step_no w imm rs1 rs2 tlb ic fetch_txns waiting final final_mem trace cause trap_address
    Hinvariant Hwait Hmachine Hsource_fetch Hfetch_bus Hrun Htrap)
    as (fetched & t_fetch & fault_priv & context & fault_pc & executed & t_virtual & Hmatch & Hvirtual & Hlabel).
  set (entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  pose proof Hmatch as (_ & _ & _ & _ & Hfetched & Hcache & Hfetch_frame).
  assert (Hentry : R_hart (set_tlb h tlb) entry) by (apply R_hart_put_sail_nextpc; exact Hfetched).
  assert (Hentry_cache : R_scalar_direct_translation_cache tlb entry).
  { apply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hcache].
    unfold entry, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  pose proof (scalar_board_controls_through_translation s fetched entry Hfetch_frame
    ltac:(reflexivity)) as Hentry_frame.
  assert (Hentry_controls : scalar_exact_board_sv39_controls 0x80000000 entry).
  { eapply scalar_exact_board_sv39_controls_frame;
      [|exact (scalar_exact_boundary_controls _ _ _ _ Hboundary)].
    intros r Hin. apply Hentry_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  pose proof (Hpmm eff (fun _ => Hmachine)) as Heffective_pmm.
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_frame Heffective_pmm) as Hentry_pmm.
  assert (Hhandler : forall exc,
    sail_exception_outcome context = HTrap false (exception_code exc) va ->
    let code := exception_code exc in
    let delegated := (negb (bool_decide (hart_priv h = PrivM)) &&
      bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)).
  { intros exc _ code delegated vec. split.
    - intros _. exact Hstatus_bits.
    - exact (Hvec code). }
  destruct (scalar_exact_board_singleton_store_translation_trap_boundary_from_virtual_framed
    sys h s step_no w imm rs1 rs2 tlb ic fetch_txns fetched t_fetch waiting final final_mem trace
    entry fault_priv context fault_pc executed t_virtual Hboundary Hwait Hnone Hmatch
    Hpaging Hsatp Hstatus Hlegal Heffective_pmm Hplan Hepc Hsd Hhandler Hentry Hentry_cache
    Hentry_controls Hentry_pmm Hvirtual Hrun)
    as [(exc & walk & _ & _ & _ & _ & Hmemory & Hsource & _ & Hclock & Hboundary'
      & Hram & Hcache' & Hcontrols)
      | (pa & pbmt & translated & t_translate & Htranslated)].
  - left.
    set (trapped := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code exc) va).
    set (sys' := scalar_source_board_tick (scalar_source_board trapped sys ram)).
    pose proof (scalar_exact_board_reachable_ram_round_invariant initial_ram disk sectors
      sys h s step_no sys' trapped final ram fetch_txns walk 4 raw (decode32 raw) tlb ic
      (sail_exception_outcome context) Hinvariant Hsource_fetch Hfetch_bus Hsource Hcache'
      Hram (fun _ Hcoherent => Hcoherent) Hclock Hboundary') as Hnext.
    exists walk, trapped, sys'.
    split; [exact Hmemory|].
    rewrite <- Hlabel.
    exact (conj Hsource (conj Hclock (conj Hnext Hcontrols))).
  - right. exists fetched, pa, pbmt, translated, t_translate.
    exact Htranslated.
Qed.
