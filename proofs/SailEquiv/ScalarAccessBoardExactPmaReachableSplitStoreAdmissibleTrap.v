(** * Replay a reachable split STORE trap on served RAM and protection routes *)
From Stdlib Require Import List ZArith Lia.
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
  ScalarAccessExecuteStore ScalarAccessBoardExactPmaObservedSplitStoreProtectionData
  RamChunks ScalarAccessWriteRangeServedPageFault ScalarAccessBoardExactPmaFetchReplay ScalarAccessSourceRamTrace ICacheBoundary
  ScalarAccessBoardExactPmaRamRoundInvariant
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessVirtualWrite
  ScalarAccessBoardExactPmaSuccessfulStoreFragmentRoute.

Import ListNotations.
Open Scope Z_scope.

(** Accepted physical routes stay inside RAM, with the high walk served on
    the RAM and TLB produced by the committed low fragment. *)
Definition scalar_exact_board_split_store_accepted_routes_are_ram
    sys h tlb va first width bytes : Prop :=
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let ram := sys_ram sys in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat second in
  let low_bytes := firstn len_low bytes in
  (forall pa walk tlb' attrs,
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa first AccStore false false = Some attrs ->
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len_low = true) /\
  (forall pa_low mid_tlb walk_low pa_high tlb' walk_high attrs,
    let mid_ram := mem_write_bytes ram pa_low low_bytes in
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
    bus_txns_step bus walk_low ram ram ->
    bus_txns_step bus (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)) ram mid_ram ->
    translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high tlb') ->
    bus_txns_step bus walk_high mid_ram mid_ram ->
    pma_check_range cfg pa_high second AccStore false false = Some attrs ->
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high len_high = true).

Theorem scalar_exact_board_reachable_split_store_admissible_trap_from_accepted_ram_routes `{FloatOps}
    initial_ram disk sectors sys h s step_no w (imm : bv 12) rs1 rs2 first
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
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat second in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let low_bytes := firstn len_low bytes in
  let payload := scalar_store_payload w (read_xreg h rs2) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  scalar_pmm_disabled s PrivM ->
  fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus fetch_txns ram ram ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) ->
  translation_active cs eff = true ->
  scalar_exact_board_split_store_accepted_routes_are_ram sys h tlb va first width bytes ->
  (forall exc retained_tlb data_txns trapped final_ram,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes data_txns
      (StoreFault exc trap_address [] retained_tlb) ->
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns))
      trapped final_ram ->
    bus_txns_step bus data_txns ram final_ram ->
    icache_byte_matches_ram ram ic ->
    icache_byte_matches_ram final_ram ic) ->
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
    exists exc retained_tlb data_txns final_ram trapped sys',
      cause = exception_code exc /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes data_txns
        (StoreFault exc trap_address [] retained_tlb) /\
      bus_txns_step bus data_txns ram final_ram /\
      waiting = false /\
      final_mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
      sys_ram sys' = final_ram /\ hart_icache trapped = ic /\ hart_tlb trapped = retained_tlb /\
      hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) bus h ram
        (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns)) trapped final_ram /\
      scalar_board_clocked_macro_execution board step_no sys h s sys' trapped final /\
      scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' trapped final /\
      scalar_board_controls_preserved s final.
Proof.
  intros board cfg handle rom ram mem bus raw cs priv eff va width second va_high len_low len_high
    bytes low_bytes payload sampled Hinvariant Hwait Hmachine Hsource_fetch Hfetch_bus
    Hbounds Hsplit Hactive [Hram_low Hram_high] Hcache_policy Hrun Htrap.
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
    let code := exception_code exc in
    let delegated := (negb (bool_decide (priv = PrivM)) &&
      bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)).
  { intros exc code delegated vec. split.
    - intros _. exact Hstatus_bits.
    - exact (Hvec code). }
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hfetch_bus)
    as Hsafe_fetch.
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  set (low_piece := scalar_virtual_store_piece width payload 0 first).
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hpositive : 0 < first <= 8) by lia.
  assert (Hroute : forall reported low_final low_trace,
    sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
      (ST.Store ST.Data) ai false false false) (entry, mem) (Values.Ok reported) low_final low_trace ->
    forall pa walk tlb',
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
      bus_txns_step bus walk ram ram ->
      0x80000000 <= bv_unsigned pa).
  {
    intros reported low_final low_trace Hlow_run pa walk tlb' Htrans Hbus.
    exact (proj2 (scalar_exact_board_successful_store_fragment_routes_in_ram 0x80000000
      (set_tlb h tlb) entry rom ram va first ai low_piece reported low_final low_trace
      ltac:(lia) Hpositive Hentry Hentry_cache Hpaging Hsatp Hentry_controls Hlegal
      eq_refl Hram_low Hlow_run pa walk tlb' Htrans Hbus)).
  }
  exists fetched, t_fetch, fault_priv, context, fault_pc, executed, t_virtual.
  split; [exact Hmatch|]. split; [exact Hvirtual|]. split; [exact Hlabel|].
  assert (Hexact : exists exc target retained_tlb data_txns final_ram trapped sys',
    sail_exception_outcome context = HTrap false (exception_code exc) target /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes data_txns
      (StoreFault exc target [] retained_tlb) /\
    waiting = false /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation (sail_exception_outcome context) (fetch_txns ++ data_txns)) trapped final_ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' trapped final /\
    R_scalar_exact_board_boundary 0x80000000 sys' trapped final /\
    sys_ram sys' = final_ram /\ hart_icache trapped = ic /\ hart_tlb trapped = retained_tlb /\
    scalar_board_controls_preserved s final).
  {
    destruct (scalar_exact_board_split_store_error_data_boundary_from_virtual_with_controls_and_low_success_route
      sys h s step_no w imm rs1 rs2 tlb ic first fetch_txns fetched t_fetch waiting final final_mem trace
      entry fault_priv context fault_pc executed t_virtual Hboundary Hwait Hnone Hmatch
      Hpaging Hsatp Hstatus Hlegal Heffective_pmm Hbounds Hsplit Hactive Hepc Hsd
      (fun _ _ => Hhandler ExcStoreAccessFault)
      Hentry Hentry_cache Hentry_controls Hentry_pmm Hroute Hvirtual Hrun)
      as [(trapped & sys' & final_ram & data_txns & target & retained_tlb & Hwaiting & _
           & Hsource & _ & Hclock & Hboundary' & Hram & Hcache' & Htlb & Hstore & Hreported & Hcontrols)
      | [(exc & target & data_txns & retained_tlb & final_ram & Hstore & _ & Hreported & Htranslated)
      | [(pa & tlb' & walk & Hlow & Hwalk & attrs & Hpma & Houtside)
      | (pa_low & mid_tlb & walk_low & pa_high & tlb' & walk_high
          & Hlow & Hwalk_low & Hdrain & Hhigh & Hwalk_high & attrs & Hpma & Houtside)]]].
    - exists ExcStoreAccessFault, target, retained_tlb, data_txns, final_ram, trapped, sys'.
      exact (conj Hreported (conj Hstore (conj Hwaiting (conj Hsource (conj Hclock
        (conj Hboundary' (conj Hram (conj Hcache' (conj Htlb Hcontrols))))))))).
    - destruct (Htranslated Hsafe_fetch (Hhandler exc))
        as (trapped & sys' & Hwaiting & _ & Hsource & _ & Hclock & Hboundary'
          & Hram & Hcache' & Htlb & Hcontrols).
      exists exc, target, retained_tlb, data_txns, final_ram, trapped, sys'.
      exact (conj Hreported (conj Hstore (conj Hwaiting (conj Hsource (conj Hclock
        (conj Hboundary' (conj Hram (conj Hcache' (conj Htlb Hcontrols))))))))).
    - pose proof (Hram_low pa walk tlb' attrs Hlow Hwalk Hpma). congruence.
    - pose proof (Hram_high pa_low mid_tlb walk_low pa_high tlb' walk_high attrs
        Hlow Hwalk_low Hdrain Hhigh Hwalk_high Hpma) as Hinside.
      pose proof (eq_trans (eq_sym Hinside) Houtside) as Hcontradiction.
      discriminate Hcontradiction.
  }
  destruct Hexact as (exc & target & retained_tlb & data_txns & final_ram & trapped & sys'
    & Hreported & Hstore & Hwaiting & Hsource & Hclock & Hboundary' & Hram & Hcache'
    & Htlb & Hcontrols).
  assert (Htarget : target = trap_address) by congruence.
  assert (Hcause : cause = exception_code exc) by congruence.
  subst target. rewrite Hlabel in Hsource.
  assert (Hwhole : bus_txns_step bus (fetch_txns ++ data_txns) ram final_ram).
  { inversion Hsource; subst. eapply bus_txns_step_append; eassumption. }
  pose proof (ram_bus_txns_step_split (vb_ram_base board) (vb_ram_size board)
    fetch_txns data_txns ram ram final_ram Hfetch_bus Hwhole) as Hdata_bus.
  pose proof (scalar_exact_board_reachable_ram_round_invariant initial_ram disk sectors
    sys h s step_no sys' trapped final final_ram fetch_txns data_txns 4 raw (decode32 raw) tlb ic
    (HTrap false cause trap_address) Hinvariant Hsource_fetch Hfetch_bus Hsource Hcache'
    Hram (Hcache_policy exc retained_tlb data_txns trapped final_ram Hstore Hsource) Hclock Hboundary') as Hnext.
  pose proof Hclock as [[_ Hclosed _] _].
  destruct Hclosed as (closed_waiting & closed_trace & Hpaired_run).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hpaired_run)
    as (_ & _ & Hmemory & _).
  exists exc, retained_tlb, data_txns, final_ram, trapped, sys'.
  exact (conj Hcause (conj Hstore (conj Hdata_bus (conj Hwaiting (conj Hmemory
    (conj Hram (conj Hcache' (conj Htlb (conj Hsource (conj Hclock
      (conj Hnext Hcontrols))))))))))).
Qed.

Theorem scalar_exact_board_reachable_split_store_admissible_trap_with_source_cache_policy `{FloatOps}
    initial_ram disk sectors sys h s step_no w (imm : bv 12) rs1 rs2 first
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
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat second in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let low_bytes := firstn len_low bytes in
  let payload := scalar_store_payload w (read_xreg h rs2) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  scalar_pmm_disabled s PrivM ->
  fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus fetch_txns ram ram ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) ->
  translation_active cs eff = true ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  scalar_exact_board_split_store_accepted_routes_are_ram sys h tlb va first width bytes ->
  (forall exc retained_tlb data_txns trapped final_ram,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes data_txns
      (StoreFault exc trap_address [] retained_tlb) ->
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns))
      trapped final_ram ->
    bus_txns_step bus data_txns ram final_ram ->
    icache_byte_matches_ram ram ic ->
    icache_byte_matches_ram final_ram ic) ->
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
    exists exc retained_tlb data_txns final_ram trapped sys',
      cause = exception_code exc /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes data_txns
        (StoreFault exc trap_address [] retained_tlb) /\
      bus_txns_step bus data_txns ram final_ram /\
      waiting = false /\
      final_mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
      sys_ram sys' = final_ram /\ hart_icache trapped = ic /\ hart_tlb trapped = retained_tlb /\
      hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) bus h ram
        (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns)) trapped final_ram /\
      scalar_board_clocked_macro_execution board step_no sys h s sys' trapped final /\
      scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' trapped final /\
      scalar_board_controls_preserved s final.
Proof.
  intros board cfg handle rom ram mem bus raw cs priv eff va width second va_high len_low len_high
    bytes low_bytes payload sampled Hinvariant Hwait Hmachine Hsource_fetch Hfetch_bus
    Hbounds Hsplit Hactive _ Hram Hcache Hrun Hobserve.
  exact (scalar_exact_board_reachable_split_store_admissible_trap_from_accepted_ram_routes
    initial_ram disk sectors sys h s step_no w imm rs1 rs2 first fetch_txns tlb ic waiting final final_mem trace
    cause trap_address Hinvariant Hwait Hmachine Hsource_fetch Hfetch_bus Hbounds Hsplit Hactive Hram
    Hcache Hrun Hobserve).
Qed.

Theorem scalar_exact_board_reachable_split_store_admissible_trap `{FloatOps}
    initial_ram disk sectors sys h s step_no w (imm : bv 12) rs1 rs2 first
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
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat second in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let low_bytes := firstn len_low bytes in
  let payload := scalar_store_payload w (read_xreg h rs2) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  scalar_pmm_disabled s PrivM ->
  fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus fetch_txns ram ram ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) ->
  translation_active cs eff = true ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  scalar_exact_board_split_store_accepted_routes_are_ram sys h tlb va first width bytes ->
  (forall data_txns trapped final_ram,
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns))
      trapped final_ram ->
    bus_txns_step bus data_txns ram final_ram ->
    icache_byte_matches_ram ram ic ->
    icache_byte_matches_ram final_ram ic) ->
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
    exists exc retained_tlb data_txns final_ram trapped sys',
      cause = exception_code exc /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes data_txns
        (StoreFault exc trap_address [] retained_tlb) /\
      bus_txns_step bus data_txns ram final_ram /\
      waiting = false /\
      final_mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
      sys_ram sys' = final_ram /\ hart_icache trapped = ic /\ hart_tlb trapped = retained_tlb /\
      hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) bus h ram
        (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns)) trapped final_ram /\
      scalar_board_clocked_macro_execution board step_no sys h s sys' trapped final /\
      scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' trapped final /\
      scalar_board_controls_preserved s final.
Proof.
  intros board cfg handle rom ram mem bus raw cs priv eff va width second va_high len_low len_high
    bytes low_bytes payload sampled Hinvariant Hwait Hmachine Hsource_fetch Hfetch_bus
    Hbounds Hsplit Hactive Hroute Hram Hcache Hrun Hobserve.
  exact (scalar_exact_board_reachable_split_store_admissible_trap_with_source_cache_policy
    initial_ram disk sectors sys h s step_no w imm rs1 rs2 first fetch_txns tlb ic waiting final final_mem trace
    cause trap_address Hinvariant Hwait Hmachine Hsource_fetch Hfetch_bus Hbounds Hsplit Hactive Hroute Hram
    (fun _ _ data_txns trapped final_ram _ => Hcache data_txns trapped final_ram) Hrun Hobserve).
Qed.
