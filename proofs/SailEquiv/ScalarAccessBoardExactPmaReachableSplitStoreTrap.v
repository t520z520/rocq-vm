(** * Close a reachable split STORE translation trap from its source fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SailPostlude HartStateEquiv PCBridge ClockBridge
  IrqEquivUpdateFull SeqMacroOutcome BoundaryOutcomeAgreement MemComposition
  PrivEquiv_MretSretMacro FenceEquiv ScalarAccessDirectTranslationCache ScalarAccessPointerMask
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessBoardCachePostlude
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaReachableStoreErrorFromFetch
  ScalarAccessBoardExactPmaObservedStoreTrapEndpoints ScalarAccessBoardExactPmaRamRoundInvariant
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaFetchReplay PmpEquiv ICacheBoundary
  ScalarAccessExecuteStore ScalarAccessVirtualWrite.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reachable_split_store_translation_trap `{FloatOps}
    initial_ram disk sectors sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id) first
    fetch_txns tlb ic waiting final final_mem trace cause trap_address :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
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
  let va_high := @add_vec_int 64 va first in
  let low_bytes := firstn (Z.to_nat first) (word_to_le_bytes w (read_xreg h rs2)) in
  let payload := scalar_store_payload w (read_xreg h rs2) in
  let low_piece := scalar_virtual_store_piece width payload 0 first in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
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
  (forall data_txns trapped final_ram,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns))
      trapped final_ram ->
    bus_txns_step bus data_txns ram final_ram ->
    icache_byte_matches_ram ram ic ->
    icache_byte_matches_ram final_ram ic) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  (exists trapped sys' data_txns,
    waiting = false /\
    final_mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns))
      trapped (sys_ram sys') /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' trapped final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' trapped final /\
    hart_icache trapped = ic /\ scalar_board_controls_preserved s final) \/
  (exists fetched t_fetch fault_priv context fault_pc executed t_virtual,
    let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
    scalar_exact_board_fetch_match h sampled rom ram fetch_txns
      (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch /\
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) width payload
        (ST.Store ST.Data) false false false)
      (entry, mem) (Values.Err (ST.Trap (fault_priv, context, fault_pc))) executed t_virtual /\
    sail_exception_outcome context = HTrap false cause trap_address /\
    ((exists pa pbmt translated t_translate,
        sail_run handle
          (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
          (entry, mem) (Values.Ok (pa, pbmt, tt)) translated t_translate) \/
      (exists pa_low mid_regs mid_tlb walk_low tlow pa pbmt translated t_translate,
        let mid_ram := mem_write_bytes ram pa_low low_bytes in
        let mid_mem := mkSailPhysicalMemory rom mid_ram in
        translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
        bus_txns_step bus walk_low ram ram /\
        bus_txns_step bus (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)) ram mid_ram /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
          (ST.Store ST.Data) ai false false false) (entry, mem) (Values.Ok true) (mid_regs, mid_mem) tlow /\
        sail_run handle
          (Sail.translateAddr (ST.Virtaddr va_high) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
          (mid_regs, mid_mem) (Values.Ok (pa, pbmt, tt)) translated t_translate))).
Proof.
  intros board cfg irqs mtime handle rom ram mem bus raw cs priv eff va width va_high low_bytes
    payload low_piece ai sampled Hinvariant Hwait Hmachine Hsource_fetch Hfetch_bus
    Hbounds Hsplit Hactive Hroute Hcache_policy Hrun Htrap.
  pose proof Hinvariant as (Hreach & _ & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no waiting final
    final_mem trace cause trap_address Hboundary Hwait Hrun Htrap) as Hnone.
  destruct (scalar_exact_board_reachable_store_virtual_error_from_source_fetch initial_ram disk sectors
    sys h s step_no w imm rs1 rs2 tlb ic fetch_txns waiting final final_mem trace cause trap_address
    Hinvariant Hwait Hmachine Hsource_fetch Hfetch_bus Hrun Htrap)
    as (fetched & t_fetch & fault_priv & context & fault_pc & executed & t_virtual & Hmatch & Hvirtual & Hlabel).
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hfetch_bus)
    as Hsafe_fetch.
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
  destruct (scalar_exact_board_split_store_translation_trap_boundary_from_virtual_framed
    sys h s step_no w imm rs1 rs2 tlb ic first fetch_txns fetched t_fetch waiting final final_mem trace
    entry fault_priv context fault_pc executed t_virtual Hboundary Hwait Hnone Hsafe_fetch Hmatch
    Hpaging Hsatp Hstatus Hlegal Heffective_pmm Hbounds Hsplit Hactive Hepc Hsd Hhandler
    Hentry Hentry_cache Hentry_controls Hentry_pmm Hroute Hvirtual Hrun)
    as [(trapped & sys' & final_ram & data_txns & Hwaiting & Hmemory & Hsource & _ & Hclock &
          Hboundary' & Hram & Hcache' & Hcontrols) | Hphysical].
  - left.
    rewrite Hlabel in Hsource.
    pose proof (scalar_exact_board_reachable_ram_round_invariant initial_ram disk sectors
      sys h s step_no sys' trapped final final_ram fetch_txns data_txns 4 raw (decode32 raw) tlb ic
      (HTrap false cause trap_address) Hinvariant Hsource_fetch Hfetch_bus Hsource Hcache'
      Hram (Hcache_policy data_txns trapped final_ram Hsource) Hclock Hboundary') as Hnext.
    pose proof Hclock as [[_ Hclosed _] _].
    destruct Hclosed as (closed_waiting & closed_trace & Hpaired_run).
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hpaired_run)
      as (_ & _ & Hmemory' & _).
    exists trapped, sys', data_txns.
    split; [exact Hwaiting|]. split; [exact Hmemory'|]. split.
    + rewrite Hram. exact Hsource.
    + exact (conj Hclock (conj Hnext (conj Hcache' Hcontrols))).
  - right. exists fetched, t_fetch, fault_priv, context, fault_pc, executed, t_virtual.
    exact (conj Hmatch (conj Hvirtual (conj Hlabel Hphysical))).
Qed.
