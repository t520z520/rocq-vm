(** * Reachable exact-PMA dispatch for aligned STORE protection faults *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode Sv39 FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv
  IrqEquivUpdateFull SeqMacroOutcome BoundaryOutcomeAgreement ICacheBoundary
  ActualResetRHart ScalarAccessBoardInitialBare BoardCurrentPcAlignment BoardTrapVectorModes
  BoardMstatusGvaPreservation BoardMstatusSdPreservation ScalarMstatusModePreservation
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardClockSchedule ScalarAccessBoardReachableProfile ScalarAccessBoardReachableFetch
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro MemComposition
  BoardEnvcfgPmmPreservation ScalarAccessPointerMask ScalarAccessStoreRawDecode
  ScalarAccessBoardExactPmaAlignedStorePmpTrap.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_reachable_data_profile `{FloatOps}
    initial_ram disk sectors sys h s :
  let cs := hart_csr h in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_scalar_paging_profile h /\
  hart_satp_mode_legal h /\
  scalar_mstatus_mode_legal (csr_mstatus cs) /\
  sv39_pmp_addresses_legal (csr_pmp cs) /\
  is_aligned (hart_pc h) W2 = true /\
  legalize_epc (hart_pc h) = hart_pc h /\
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs /\
  (bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
  (forall cause,
    let vec := if (negb (bool_decide (hart_priv h = PrivM)) &&
                     bv_bit (csr_medeleg cs) (Z.to_N cause))%bool
               then csr_stvec cs else csr_mtvec cs in
    bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) /\
  (forall eff, (eff = PrivM -> scalar_pmm_disabled s PrivM) -> scalar_pmm_disabled s eff).
Proof.
  intros cs Hreach Hboundary.
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hlookup.
  unfold scalar_board_reset_sys in Hreach.
  destruct (reachable_scalar_board_hart_profile 0x80000000 ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys h Hreach Hlookup) as (_ & Hpaging & Hsatp & Hstatus & Hlegal).
  destruct (reachable_board_current_pc_bit0_clear board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys eq_refl Hreach) as [_ Hpc].
  pose proof (scalar_pc_half_alignment_of_bit0_clear (hart_pc h) (Hpc 0%nat h Hlookup)) as Haligned.
  pose proof (reachable_board_current_pc_legal board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys 0%nat h eq_refl Hreach Hlookup) as Hepc.
  pose proof (reachable_system_mstatus_sd_synced board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hsd.
  pose proof (reachable_board_hart_gva_clear board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hgva.
  destruct (reachable_system_trap_vector_modes_supported board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as [HMvec HSvec].
  pose proof (reachable_board_hart_envcfg_pmm_clear board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Henvcfg.
  destruct (sail_envcfg_pmm_disabled_from_hart h s (scalar_exact_boundary_hart _ _ _ _ Hboundary)
    Henvcfg) as [Hpmm_s Hpmm_u].
  split; [exact Hpaging|]. split; [exact Hsatp|]. split; [exact Hstatus|].
  split; [exact Hlegal|]. split; [exact Haligned|]. split; [exact Hepc|].
  split; [exact Hsd|]. split; [exact (conj (proj1 Hstatus) Hgva)|]. split.
  - intros cause vec. unfold vec.
    destruct (_ && _); [now apply stvec_mode_supported_values | now apply mtvec_mode_supported_values].
  - intros eff Hpmm_m.
    destruct eff; [exact Hpmm_u | exact Hpmm_s | exact (Hpmm_m eq_refl)].
Qed.

(** Recover the source fetch, the current direct TLB, and the coherent
    instruction cache from the actual generated base-instruction fetch. *)
Theorem scalar_exact_board_actual_base_fetch_match `{FloatOps}
    sys h s raw fetched t_fetch :
  let ram := sys_ram sys in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  is_aligned (hart_pc h) W2 = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
    (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  exists txns tlb ic,
    scalar_exact_board_fetch_match h sampled (sys_rom sys) ram txns
      (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch /\
    Forall scalar_ram_load_store_success txns /\
    icache_byte_matches_ram ram ic.
Proof.
  intros ram sampled mem Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual.
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hlegal Hcoherent Haligned)
    as (txns & source & result & tlb & expected & canonical & Htrace & Hmatch).
  destruct Hmatch as (Hsource & Hbus & Hagree & Hfetch & Hhart & Hcache & Hframe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hfetch Hactual)
    as (Hresult & Hregisters & Htrace_eq).
  pose proof (f_equal fst Hregisters) as Hfetched. cbn in Hfetched.
  subst expected canonical.
  rewrite Hresult in Hagree, Hfetch.
  inversion Hagree; subst.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram txns 4
    raw (decode32 raw) tlb ic ram ltac:(lia) Hcoherent Hsource Hbus) as [Hicache _].
  exists txns, tlb, ic. split.
  - exact (conj Hsource (conj Hbus (conj Hagree
      (conj Hfetch (conj Hhart (conj Hcache Hframe)))))).
  - exact (conj Htrace Hicache).
Qed.

Theorem scalar_exact_board_reachable_aligned_store_protection_fault `{FloatOps}
    initial_ram disk sectors sys h s step_no txns raw w rs1 rs2 delta tlb ic pa tlb_data walk fetched t_fetch :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let ram := sys_ram sys in
  let va := bv_add (read_xreg h rs1) delta in
  let code := exception_code ExcStoreAccessFault in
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
  bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
  decode32 raw = Some (I_Store w rs1 rs2 delta) ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    (sys_rom sys) ram txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  icache_byte_matches_ram ram (hart_icache h) ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
  bus_txns_step bus walk ram ram ->
  (pmp_check (csr_pmp cs) eff pa w AccStore = false \/
   pma_check_access cfg pa w AccStore false false = None) ->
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
  destruct (scalar_store_raw_decode raw w rs1 rs2 delta Hop Hdecode) as (imm & Hraw & Hdelta).
  subst raw delta.
  pose proof Hfetch as (Hsource & Hbus & _).
  pose proof (scalar_exact_board_fetch_trace_success h ram txns _ Hsource Hbus) as Htrace.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram txns 4
    (encode_store w imm rs1 rs2) _ tlb ic ram ltac:(lia) Hcoherent Hsource Hbus)
    as [Hicache _].
  destruct (scalar_exact_board_aligned_store_protection_trap_from_fetch sys h s step_no
    w imm rs1 rs2 tlb ic pa tlb_data txns walk fetched t_fetch Hboundary Hwait Hnone Htrace Hfetch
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
Theorem scalar_exact_board_store_protection_actual_sampled_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no raw w rs1 rs2 delta fetched t_fetch :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let ram := sys_ram sys in
  let va := bv_add (read_xreg h rs1) delta in
  let code := exception_code ExcStoreAccessFault in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  let outcome := HTrap false code va in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
  decode32 raw = Some (I_Store w rs1 rs2 delta) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state (sail_mip_before_callback s), mem)
    (ST.F_Base raw) (fetched, mem) t_fetch ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  is_aligned va w = true ->
  (forall txns tlb ic,
    fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
    bus_txns_step bus txns ram ram ->
    exists walk pa tlb_data,
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) /\
      bus_txns_step bus walk ram ram /\
      (pmp_check (csr_pmp cs) eff pa w AccStore = false \/
       pma_check_access cfg pa w AccStore false false = None)) ->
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
  destruct (scalar_exact_board_reachable_aligned_store_protection_fault initial_ram disk sectors
    sys h s step_no txns raw w rs1 rs2 delta tlb ic pa tlb_data walk fetched t_fetch Hreach
    Hboundary Hwait Hnone Hop Hdecode Hmatch Hcoherent Hpmm Halign Htranslate Hwalk Hcheck)
    as (final & trace & Hmain & Hrun & Houtcome & Hclocked & Hexact & Hicache).
  exists txns, walk, tlb_data, ic, final, trace.
  exact (conj Hmain (conj Hrun (conj Houtcome (conj Hclocked (conj Hexact Hicache))))).
Qed.
