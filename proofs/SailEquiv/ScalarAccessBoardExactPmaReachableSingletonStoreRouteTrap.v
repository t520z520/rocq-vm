(** * Replay a reachable singleton STORE translation or protection trap from its served source fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailPostlude SailRunDeterminism HartStateEquiv PmpEquiv PCBridge ClockBridge
  IrqEquivUpdateFull SeqMacroOutcome BoundaryOutcomeAgreement MemComposition
  PrivEquiv_MretSretMacro FenceEquiv ScalarAccessDirectTranslationCache ScalarAccessPointerMask
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessBoardCachePostlude
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaReachableStoreErrorFromFetch
  ScalarAccessExecuteStore ScalarAccessBoardExactPmaObservedSingletonStoreProtectionTrap
  ScalarAccessBoardExactPmaRamRoundInvariant ScalarAccessBoardExactPmaReachableSingletonStoreProtection
  ScalarAccessBoardExactPmaObservedStoreTrapEndpoints ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaMisalignedRamStoreEarlyFaultReplay
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reachable_singleton_store_route_trap `{FloatOps}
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
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let width := width_bytes_Z w in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let payload := scalar_store_payload w (read_xreg h rs2) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  scalar_pmm_disabled s PrivM ->
  fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus fetch_txns ram ram ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  exists fetched t_fetch fault_priv context fault_pc executed t_virtual,
    let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
    scalar_exact_board_fetch_match h sampled rom ram fetch_txns
      (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch /\
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) width payload
        (ST.Store ST.Data) false false false)
      (entry, mem) (Values.Err (ST.Trap (fault_priv, context, fault_pc))) executed t_virtual /\
    sail_exception_outcome context = HTrap false cause trap_address /\
    ((exists exc retained_tlb walked trapped sys',
      cause = exception_code exc /\
      bus_txns_step bus walked ram ram /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walked
        (StoreFault exc trap_address [] retained_tlb) /\
      ((translate_addr_direct cfg cs tlb priv AccStore va walked (TransFault exc) /\
        retained_tlb = tlb /\ executed = (entry, mem)) \/
       exists pa translated,
        exc = ExcStoreAccessFault /\
        translate_addr_direct cfg cs tlb priv AccStore va walked (TransOk pa retained_tlb) /\
        executed = (translated, mem)) /\
      waiting = false /\
      final_mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
      sys_ram sys' = ram /\ hart_icache trapped = ic /\ hart_tlb trapped = retained_tlb /\
      hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) bus h ram
        (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ walked)) trapped (sys_ram sys') /\
      scalar_board_clocked_macro_execution board step_no sys h s sys' trapped final /\
      scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' trapped final /\
      scalar_board_controls_preserved s final) \/
    (exists pa tlb' walk translated t_translate attrs,
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') /\
      bus_txns_step bus walk ram ram /\
      pma_check_range cfg pa width AccStore false false = Some attrs /\
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = false /\
      sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
        (entry, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) t_translate)).
Proof.
  intros board cfg handle rom ram mem bus raw cs priv eff va width bytes payload sampled
    Hinvariant Hwait Hmachine Hsource_fetch Hfetch_bus Hplan Hactual Htrap.
  destruct (scalar_exact_board_reachable_singleton_store_protection_trap initial_ram disk sectors
    sys h s step_no w imm rs1 rs2 fetch_txns tlb ic waiting final final_mem trace cause trap_address
    Hinvariant Hwait Hmachine Hsource_fetch Hfetch_bus Hplan Hactual Htrap)
    as (fetched & t_fetch & fault_priv & context & fault_pc & executed & t_virtual & Hmatch &
      Hvirtual & Hlabel & [Hprotection | [Htranslation | Hphysical]]).
  all: exists fetched, t_fetch, fault_priv, context, fault_pc, executed, t_virtual;
    split; [exact Hmatch|]; split; [exact Hvirtual|]; split; [exact Hlabel|].
  - left. destruct Hprotection as (pa & retained_tlb & walk & translated & trapped & sys' & Hcause &
      Htranslate & Hwalk & Hstore & Hend & Hwaiting & Hmemory & Hram & Hcache & Htlb & Hsource & Hclock &
      Hnext & Hcontrols).
    exists ExcStoreAccessFault, retained_tlb, walk, trapped, sys'.
    split; [exact Hcause|]. split; [exact Hwalk|]. split; [exact Hstore|]. split.
    + right. exists pa, translated. exact (conj eq_refl (conj Htranslate Hend)).
    + exact (conj Hwaiting (conj Hmemory (conj Hram (conj Hcache (conj Htlb
        (conj Hsource (conj Hclock (conj Hnext Hcontrols)))))))).
  - left. destruct Htranslation as (exc & walk & Htranslate & Hwalk & Hstore & Hfault & Hexecuted).
    change (sail_exception_outcome context = HTrap false (exception_code exc) va) in Hfault.
    assert (Hcause : cause = exception_code exc) by congruence.
    assert (Htarget : trap_address = va) by congruence. subst trap_address.
    pose proof Hinvariant as (Hreach & _ & Hboundary).
    destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
      as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
    pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no waiting final
      final_mem trace cause va Hboundary Hwait Hactual Htrap) as Hnone.
    pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hfetch_bus) as Hsafe.
    assert (Hactive : translation_active cs eff = true) by (inversion Htranslate; assumption).
    destruct (scalar_exact_board_misaligned_store_initial_translation_fault_from_fetch_with_controls
      sys h s step_no w imm rs1 rs2 tlb ic 0 exc fetch_txns walk fetched t_fetch
      Hboundary Hwait Hnone Hsafe Hmatch Hpaging Hsatp Hstatus Hlegal (Hpmm eff (fun _ => Hmachine))
      (or_intror Hplan) Hactive Htranslate Hwalk Hepc Hsd (fun _ => Hstatus_bits) (Hvec (exception_code exc)))
      as (kfinal & ktrace & _ & Hsource & Hrun & _ & Hclock & Hboundary' & Hcontrols).
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
      as (Hwaiting & Hend & Hmemory & Htrace).
    subst kfinal ktrace.
    set (trapped := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code exc) va).
    set (sys' := scalar_source_board_tick (scalar_source_board trapped sys ram)).
    destruct (scalar_exact_store_trap_source_endpoint_frames sys h tlb ic ram exc va) as (Hram & Hcache).
    assert (Htlb : hart_tlb trapped = tlb).
    { unfold trapped, apply_trap, take_trap. cbn beta zeta. destruct (negb _ && _)%bool; reflexivity. }
    pose proof (scalar_exact_board_reachable_ram_round_invariant initial_ram disk sectors
      sys h s step_no sys' trapped final ram fetch_txns walk 4 raw (decode32 raw) tlb ic
      (HTrap false (exception_code exc) va) Hinvariant Hsource_fetch Hfetch_bus Hsource Hcache Hram
      (fun _ Hcoherent => Hcoherent) Hclock Hboundary') as Hnext.
    exists exc, tlb, walk, trapped, sys'.
    split; [exact Hcause|]. split; [exact Hwalk|]. split; [exact Hstore|]. split.
    + left. exact (conj Htranslate (conj eq_refl Hexecuted)).
    + split; [exact Hwaiting|]. split; [exact Hmemory|]. split; [exact Hram|].
      split; [exact Hcache|]. split; [exact Htlb|]. split.
      * rewrite Hcause. exact Hsource.
      * exact (conj Hclock (conj Hnext Hcontrols)).
  - right. exact Hphysical.
Qed.
