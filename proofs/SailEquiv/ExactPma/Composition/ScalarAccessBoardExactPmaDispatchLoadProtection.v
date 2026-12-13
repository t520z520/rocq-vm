(** * Reachable exact-PMA dispatch for aligned LOAD protection denials *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode Sv39 FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull
  SeqMacroOutcome BoundaryOutcomeAgreement ICacheBoundary
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardClockSchedule
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessPointerMask
  MemComposition ScalarAccessLoadRawDecode ScalarAccessBoardExactPmaAlignedLoadPmpTrap
  ScalarAccessBoardExactPmaDispatchStoreProtection.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_reachable_aligned_load_protection_fault `{FloatOps}
    initial_ram disk sectors sys h s step_no txns raw w signed rd rs delta tlb ic pa tlb_data walk fetched t_fetch :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let va := bv_add (read_xreg h rs) delta in
  let code := exception_code ExcLoadAccessFault in
  let htrap := apply_trap (set_icache (set_tlb h tlb_data) ic) false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  let outcome := HTrap false code va in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
  decode32 raw = Some (I_Load w signed rd rs delta) ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    (sys_rom sys) ram txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  icache_byte_matches_ram ram (hart_icache h) ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) ->
  bus_txns_step bus walk ram ram ->
  (pmp_check (csr_pmp cs) eff pa w AccLoad = false \/
   pma_check_access cfg pa w AccLoad false false = None) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation outcome (txns ++ walk)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache htrap).
Proof.
  intros cs priv eff ram va code htrap sys_final mem handle outcome
    Hreach Hboundary Hwait Hnone Hop Hdecode Hfetch Hcoherent Hpmm_m
    Halign Htranslate Hwalk Hprotection.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hnonguest & Hvec & Hpmm).
  destruct (scalar_load_raw_decode raw w signed rd rs delta Hop Hdecode) as (imm & Hraw & Hdelta & Hwidth).
  subst raw delta.
  pose proof Hfetch as (Hsource & Hbus & _).
  pose proof (scalar_exact_board_fetch_trace_success h ram txns _ Hsource Hbus) as Htrace.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram txns 4
    (encode_load w signed imm rs rd) _ tlb ic ram ltac:(lia) Hcoherent Hsource Hbus)
    as [Hicache _].
  destruct (scalar_exact_board_aligned_load_protection_trap_from_fetch sys h s step_no
    w signed imm rs rd tlb ic pa tlb_data txns walk fetched t_fetch Hwidth Hboundary Hwait Hnone Htrace Hfetch
    Hpaging Hsatp Hstatus Hlegal (Hpmm eff Hpmm_m) Halign Htranslate Hwalk Hprotection Hepc Hsd
    (fun _ => Hnonguest) (Hvec code)) as (final & trace & Hmain & Hrun & Houtcome & Hclocked & Hexact).
  exists final, trace. split; [exact Hmain|]. split; [exact Hrun|].
  split; [exact Houtcome|]. split; [exact Hclocked|]. split; [exact Hexact|].
  change (icache_byte_matches_ram ram (hart_icache htrap)).
  unfold htrap, apply_trap, take_trap. cbn beta zeta.
  destruct (_ && _); exact Hicache.
Qed.

(** Compose the actual sampled base fetch with an aligned protection
    route certified for the direct TLB selected by that fetch. *)
Theorem scalar_exact_board_load_protection_actual_sampled_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no raw w signed rd rs delta fetched t_fetch :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let va := bv_add (read_xreg h rs) delta in
  let code := exception_code ExcLoadAccessFault in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  let outcome := HTrap false code va in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
  decode32 raw = Some (I_Load w signed rd rs delta) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state (sail_mip_before_callback s), mem)
    (ST.F_Base raw) (fetched, mem) t_fetch ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  is_aligned va w = true ->
  (forall txns tlb ic,
    fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
    bus_txns_step bus txns ram ram ->
    exists walk pa tlb_data,
      translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
      bus_txns_step bus walk ram ram /\
      (pmp_check (csr_pmp cs) eff pa w AccLoad = false \/
       pma_check_access cfg pa w AccLoad false false = None)) ->
  exists txns walk tlb_data ic final trace,
    let htrap := apply_trap (set_icache (set_tlb h tlb_data) ic) false code va in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation outcome (txns ++ walk)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache htrap).
Proof.
  intros cs priv eff ram va code mem handle outcome
    Hreach Hboundary Hwait Hnone Hop Hdecode Hcoherent Hactual Hpmm Halign Hroute.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched t_fetch
    Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (txns & tlb & ic & Hmatch & _).
  pose proof Hmatch as (Hsource & Hbus & _).
  destruct (Hroute txns tlb ic Hsource Hbus) as (walk & pa & tlb_data & Htranslate & Hwalk & Hcheck).
  destruct (scalar_exact_board_reachable_aligned_load_protection_fault initial_ram disk sectors
    sys h s step_no txns raw w signed rd rs delta tlb ic pa tlb_data walk fetched t_fetch Hreach
    Hboundary Hwait Hnone Hop Hdecode Hmatch Hcoherent Hpmm Halign Htranslate Hwalk Hcheck)
    as (final & trace & Hmain & Hrun & Houtcome & Hclocked & Hexact & Hicache).
  exists txns, walk, tlb_data, ic, final, trace.
  exact (conj Hmain (conj Hrun (conj Houtcome (conj Hclocked (conj Hexact Hicache))))).
Qed.
