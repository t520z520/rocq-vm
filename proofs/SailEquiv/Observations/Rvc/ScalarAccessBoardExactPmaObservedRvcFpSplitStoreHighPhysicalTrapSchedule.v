(** * Focused compressed FP split-store high-physical trap classifier

    This is the compressed-fetch adapter for the checked FP high-fragment core.
    It recovers the actual served compressed instruction and exposes the exact
    two-fragment translation route required by the core. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunBindInversion SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  ClockBridge HartStateEquiv MachineRegisterEquiv IrqEquivUpdateFull JumpAlignment ScalarAccessFpStoreExecution ScalarAccessFpLoadExecution
  ScalarAccessRvcFpEnabledDecode
  ScalarAccessBoardExactPmaObservedCompressedTrapFetchFocused
  ScalarAccessBoardExactPmaObservedRvcFpSplitStoreHighPhysicalTrap ScalarAccessBoardExactPmaCacheRepairableRound ScalarAccessBoardExactPmaCacheRepairableSchedule ScalarAccessFpStoreExecution ScalarAccessFpLoadExecution ScalarAccessBoardExactPmaFpSplitStoreHighPhysicalFault
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardControls ScalarAccessPointerMask ScalarAccessSetupPmm ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchMatch ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ICacheBoundary.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.

Local Definition rvc_fp_high_board := sail_rva20s64_board_config 0x80000000.
Local Definition rvc_fp_high_cfg := board_to_platform_cfg rvc_fp_high_board 0.
Local Definition rvc_fp_high_handle := sail_scalar_physical_effects rvc_fp_high_board.
Local Definition rvc_fp_high_bus :=
  ram_bus_step (vb_ram_base rvc_fp_high_board) (vb_ram_size rvc_fp_high_board).
Local Definition rvc_fp_high_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Lemma rvc_fp_high_use_fixed_clock i s b waiting final final_mem trace :
  input_exit_wait i = false -> macro_ticks_once i ->
  sail_macro_step rvc_fp_high_handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s b waiting final final_mem trace ->
  sail_macro_step rvc_fp_high_handle (input_step_no i) false (fun _ => true)
    s b waiting final final_mem trace.
Proof.
  intros Hexit Htick Hrun. rewrite Hexit in Hrun.
  unfold sail_macro_step, sail_macro_program in *.
  apply sail_run_bind_decompose in Hrun.
  destruct Hrun as (result & middle & before & after & Hmain & Hclock & ->).
  eapply sail_run_bind; [exact Hmain|]. now rewrite Htick in Hclock.
Qed.

(** The route is supplied only after the actual focused fetch has identified the
    compressed FP store. The low fragment is committed before the high walk faults. *)
Definition scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_admission
    (require_coherence : bool) i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  forall waiting final final_mem trace,
    sail_macro_step rvc_fp_high_handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc cause target,
      sail_macro_observes_hart_outcome rvc_fp_high_handle (input_step_no i)
        (input_exit_wait i) s mem waiting trace (HTrap false cause target) /\
      sail_macro_observation rvc_fp_high_handle (input_step_no i) (input_exit_wait i)
        initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = true /\
      forall half, ST.instr_info_instbits info = bv_zero_extend 32 half ->
      forall sys h tlb ic fetch_txns fetched t_fetch,
        R_scalar_exact_board_boundary 0x80000000 sys h s ->
        mem = rvc_fp_high_memory sys ->
        scalar_exact_board_fetch_match_witness h
          (sample_retirement_state (sail_mip_before_callback s)) (sys_rom sys) (sys_ram sys)
          fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        exists rs src (imm : bv 12) first walk_low pa_low mid_tlb walk_high pa_high pmp_fault final_tlb,
          decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
          let cs := hart_csr h in let priv := hart_priv h in
          let eff := effective_priv cs priv AccStore in
          let w := scalar_fp_access_width Fp64 in
          let va := bv_add (read_xreg h rs) (sext64 imm) in
          let va_high := @add_vec_int 64 va first in
          let bytes := word_to_le_bytes w (read_freg h src) in
          let low_bytes := firstn (Z.to_nat first) bytes in
          let mid_ram := mem_write_bytes (sys_ram sys) pa_low low_bytes in
          is_aligned va w = false /\ 0 < first < width_bytes_Z w /\
          @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
            ST.returnM (first, width_bytes_Z w - first) /\
          translation_active cs eff = true /\
          translate_addr_direct rvc_fp_high_cfg cs tlb priv AccStore va walk_low
            (TransOk pa_low mid_tlb) /\
          bus_txns_step rvc_fp_high_bus walk_low (sys_ram sys) (sys_ram sys) /\
          scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low
            (Z.to_nat first) pma_ram_attrs) = None /\
          sail_physical_byte_range (vb_ram_base rvc_fp_high_board)
            (vb_ram_size rvc_fp_high_board) pa_low (Z.to_nat first) = true /\
          translate_addr_direct rvc_fp_high_cfg cs mid_tlb priv AccStore va_high walk_high
            (TransOk pa_high final_tlb) /\
          bus_txns_step rvc_fp_high_bus walk_high mid_ram mid_ram /\
          (match pmp_fault with
           | Some fault =>
               sail_physical_byte_range (vb_ram_base rvc_fp_high_board)
                 (vb_ram_size rvc_fp_high_board) pa_high
                 (Z.to_nat (width_bytes_Z w - first)) = true /\
               scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high
                 (Z.to_nat (width_bytes_Z w - first)) pma_ram_attrs) = Some fault
           | None => pma_check_range rvc_fp_high_cfg pa_high (width_bytes_Z w - first)
               AccStore false false = None
           end) /\
          cause = exception_code ExcStoreAccessFault /\
          target = match pmp_fault with Some fault => scalar_fault_address va_high pa_high fault
                   | None => va_high end /\
          (require_coherence = true ->
            icache_byte_matches_ram (sys_ram sys) ic ->
            icache_byte_matches_ram mid_ram ic).

Definition scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_input :=
  scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_admission true.

Definition scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_repair_input :=
  scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_admission false.

(** This classifier is the compressed analogue of the noncompressed high-store
    schedule's fetch-to-route step. *)
Theorem scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_classify
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_fetch_fault_invariant SailFloatOps initial_ram disk sectors sys h s ->
  scalar_pmm_disabled s PrivM ->
  scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_admission true i s
    (rvc_fp_high_memory sys) ->
  sail_macro_step rvc_fp_high_handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (rvc_fp_high_memory sys) waiting final final_mem trace ->
  exists half fetch_txns tlb ic fetched t_fetch rs src (imm : bv 12) compressed
    first walk_low pa_low mid_tlb walk_high pa_high pmp_fault final_tlb cause target,
    scalar_exact_board_fetch_match_witness h
      (sample_retirement_state (sail_mip_before_callback s)) (sys_rom sys) (sys_ram sys)
      fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
      (ST.F_RVC half) tlb fetched t_fetch /\
    decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
    sail_misa_c_enabled fetched /\
    (exists tr, sail_run (with_registers reject_effects)
      (Sail.ext_decode_compressed half) fetched compressed fetched tr) /\
    Sail.execute compressed = ST.returnM (ST.ExecuteAs
      (scalar_sail_fp_store Fp64 imm rs src)) /\
    is_aligned (bv_add (read_xreg h rs) (sext64 imm)) (scalar_fp_access_width Fp64) = false /\
    0 < first < width_bytes_Z (scalar_fp_access_width Fp64) /\
    @Sail.split_on_page_boundary 64 (bv_add (read_xreg h rs) (sext64 imm))
      (width_bytes_Z (scalar_fp_access_width Fp64)) =
      ST.returnM (first, width_bytes_Z (scalar_fp_access_width Fp64) - first) /\
    translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccStore) = true /\
    translate_addr_direct rvc_fp_high_cfg (hart_csr h) tlb (hart_priv h) AccStore
      (bv_add (read_xreg h rs) (sext64 imm)) walk_low (TransOk pa_low mid_tlb) /\
    bus_txns_step rvc_fp_high_bus walk_low (sys_ram sys) (sys_ram sys) /\
    scalar_first_denied (scalar_physical_checks (hart_csr h)
      (effective_priv (hart_csr h) (hart_priv h) AccStore) AccStore pa_low
      (Z.to_nat first) pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base rvc_fp_high_board)
      (vb_ram_size rvc_fp_high_board) pa_low (Z.to_nat first) = true /\
    translate_addr_direct rvc_fp_high_cfg (hart_csr h) mid_tlb (hart_priv h) AccStore
      (@add_vec_int 64 (bv_add (read_xreg h rs) (sext64 imm)) first) walk_high
      (TransOk pa_high final_tlb) /\
    bus_txns_step rvc_fp_high_bus walk_high
      (mem_write_bytes (sys_ram sys) pa_low
        (firstn (Z.to_nat first) (word_to_le_bytes (scalar_fp_access_width Fp64)
          (read_freg h src))))
      (mem_write_bytes (sys_ram sys) pa_low
        (firstn (Z.to_nat first) (word_to_le_bytes (scalar_fp_access_width Fp64)
          (read_freg h src)))) /\
    (match pmp_fault with
     | Some fault =>
         sail_physical_byte_range (vb_ram_base rvc_fp_high_board)
           (vb_ram_size rvc_fp_high_board) pa_high
           (Z.to_nat (width_bytes_Z (scalar_fp_access_width Fp64) - first)) = true /\
         scalar_first_denied (scalar_physical_checks (hart_csr h)
           (effective_priv (hart_csr h) (hart_priv h) AccStore) AccStore pa_high
           (Z.to_nat (width_bytes_Z (scalar_fp_access_width Fp64) - first)) pma_ram_attrs) = Some fault
     | None => pma_check_range rvc_fp_high_cfg pa_high
         (width_bytes_Z (scalar_fp_access_width Fp64) - first) AccStore false false = None
     end) /\
    cause = exception_code ExcStoreAccessFault /\ target =
      match pmp_fault with
      | Some fault => scalar_fault_address
          (@add_vec_int 64 (bv_add (read_xreg h rs) (sext64 imm)) first) pa_high fault
      | None => @add_vec_int 64 (bv_add (read_xreg h rs) (sext64 imm)) first
      end /\
    (icache_byte_matches_ram (sys_ram sys) ic ->
      icache_byte_matches_ram
        (mem_write_bytes (sys_ram sys) pa_low
          (firstn (Z.to_nat first) (word_to_le_bytes (scalar_fp_access_width Fp64)
            (read_freg h src)))) ic).
Proof.
  intros Hinvariant HpmmM
    (Hexit & Htick & Hfs & Hadmit) Hrun.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  destruct (Hadmit waiting final final_mem trace Hrun)
    as (info & fault_priv & context & fault_pc & cause & target & Hobserved & Htyped
      & Hcompressed & Hroute).
  pose proof (rvc_fp_high_use_fixed_clock i s (rvc_fp_high_memory sys) waiting final final_mem
    trace Hexit Htick Hrun) as Hfixed.
  rewrite Hexit in Htyped, Hobserved.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches_focused
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace cause target
    (ST.Trap (fault_priv, context, fault_pc)) info Hinvariant Hfixed Hobserved Htyped Hcompressed)
    as (Hwait & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & Hsafe).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s
    (input_step_no i) waiting final final_mem trace cause target Hboundary Hwait Hfixed Hobserved)
    as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s
    Hreach Hboundary) as (Hpaging & Hsatp & Hstatus & Hpmp & _ & Hepc & Hsd & Hgva & Hvec & Hpmm).
  specialize (Hroute half Hbits sys h tlb ic fetch_txns fetched t_fetch Hboundary eq_refl Hmatch).
  destruct Hroute as (rs & src & imm & first & walk_low & pa_low & mid_tlb
    & walk_high & pa_high & pmp_fault & final_tlb & Hdecode16
    & Halign & Hcross & Hsplit & Hactive & Hlow & Hwalklow & Hallow & Hrange & Hhigh
    & Hwalkhigh & Hdeny & Hcause & Htarget & Hpreserve).
  destruct (scalar_exact_board_fetched_rvc_fp_store_decode sys h s _ _ tlb fetched t_fetch
    half rs src imm Hboundary Hmatch Hfs Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  exists half, fetch_txns, tlb, ic, fetched, t_fetch, rs, src, imm, compressed,
    first, walk_low, pa_low, mid_tlb, walk_high, pa_high, pmp_fault, final_tlb, cause, target.
  split; [exact Hmatch|].
  split; [exact Hdecode16|].
  split; [exact HC|].
  split; [exact Hdecode|].
  split; [exact Hexecute|].
  split; [exact Halign|].
  split; [exact Hcross|].
  split; [exact Hsplit|].
  split; [exact Hactive|].
  split; [exact Hlow|].
  split; [exact Hwalklow|].
  split; [exact Hallow|].
  split; [exact Hrange|].
  split; [exact Hhigh|].
  split; [exact Hwalkhigh|].
  split; [exact Hdeny|].
  split; [exact Hcause|].
  split; [exact Htarget|].
  intro Hcache.
  apply (Hpreserve eq_refl Hcache).
Qed.

Local Lemma scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_round
    require_coherence initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_fetch_fault_invariant SailFloatOps initial_ram disk sectors sys h s ->
  scalar_pmm_disabled s PrivM ->
  scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_admission require_coherence i s
    (rvc_fp_high_memory sys) ->
  sail_macro_step rvc_fp_high_handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (rvc_fp_high_memory sys) waiting final final_mem trace ->
  exists sys1 h1 observation,
    final_mem = rvc_fp_high_memory sys1 /\
    @scalar_exact_board_cache_repairable_round SailFloatOps initial_ram disk sectors
      i sys h s waiting sys1 h1 final trace observation /\
    (require_coherence = true -> icache_byte_matches_ram (sys_ram sys1) (hart_icache h1)).
Proof.
  intros Hinvariant HpmmM (Hexit & Htick & Hfs & Hadmit) Hrun.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  destruct (Hadmit waiting final final_mem trace Hrun)
    as (info & fault_priv & context & fault_pc & cause & target & Hobserved & Htyped
      & Hcompressed & Hroute).
  pose proof (rvc_fp_high_use_fixed_clock i s (rvc_fp_high_memory sys) waiting final final_mem
    trace Hexit Htick Hrun) as Hfixed.
  rewrite Hexit in Htyped, Hobserved.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches_focused
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace cause target
    (ST.Trap (fault_priv, context, fault_pc)) info Hinvariant Hfixed Hobserved Htyped Hcompressed)
    as (Hwait & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & Hsafe).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s
    (input_step_no i) waiting final final_mem trace cause target Hboundary Hwait Hfixed Hobserved)
    as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s
    Hreach Hboundary) as (Hpaging & Hsatp & Hstatus & Hpmp & _ & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct (Hroute half Hbits sys h tlb ic fetch_txns fetched t_fetch Hboundary eq_refl Hmatch)
    as (rs & src & imm & first & walk_low & pa_low & mid_tlb
      & walk_high & pa_high & pmp_fault & final_tlb
      & Hdecode16 & Halign & Hcross & Hsplit & Hactive
      & Hlow & Hwalklow & Hallow & Hrange & Hhigh & Hwalkhigh & Hdeny
      & Hcause & Htarget & Hpreserve).
  destruct (scalar_exact_board_fetched_rvc_fp_store_decode sys h s _ _ tlb fetched t_fetch
    half rs src imm Hboundary Hmatch Hfs Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  destruct (@scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap
    SailFloatOps sys h s (input_step_no i) half Fp64 rs src imm first walk_low pa_low
    mid_tlb walk_high pa_high pmp_fault final_tlb tlb ic fetch_txns fetched compressed t_fetch waiting final final_mem
    trace cause target Hdecode16 HC Hdecode Hexecute Hfs Hboundary Hwait Hnone Hmatch
    Hpaging Hsatp Hstatus Hpmp
    (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccStore) (fun _ => HpmmM))
    ltac:(intros entry postfetch Hentry Hcache Hcontrols;
      destruct (scalar_exact_board_fp_split_store_high_physical_fault_from_walks
        postfetch mid_tlb final_tlb entry (sys_rom sys) (sys_ram sys)
        (bv_add (read_xreg h rs) (sext64 imm)) pa_low pa_high pmp_fault
        Fp64 first (read_freg h src) walk_low walk_high
        Hentry Hcache Hpaging Hsatp Hpmp Hcontrols
        Halign Hcross Hsplit Hactive Hlow Hwalklow Hallow Hrange Hhigh Hwalkhigh Hdeny)
        as (body & t_write & Hdata & Hdata_cache & Hframe & Hstore & _ & Hbus & Hsafe_data & Hvirtual);
      exists body, (ST.E_SAMO_Access_Fault tt), t_write;
      cbn zeta;
      split; [exact Hdata|]; split; [exact Hdata_cache|]; split; [exact Hframe|];
      split; [constructor|];
      exact (conj Hstore (conj Hbus (conj Hsafe_data Hvirtual))))
    Hepc Hsd (fun exc' _ => conj (fun _ => Hgva) (Hvec (exception_code exc'))) Hfixed Hobserved)
    as (trapped & _ & _ & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  exists
    (scalar_source_board_tick (scalar_source_board trapped sys
      (mem_write_bytes (sys_ram sys) pa_low
        (firstn (Z.to_nat first) (word_to_le_bytes (scalar_fp_access_width Fp64)
          (read_freg h src)))))),
    trapped,
    (mkHartMacroObservation (HTrap false cause target)
      (fetch_txns ++ walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low
        (firstn (Z.to_nat first) (word_to_le_bytes (scalar_fp_access_width Fp64)
          (read_freg h src)))) ++ walk_high)).
  split; [exact Hmem|].
  split.
  - constructor.
    + exact Hlabel.
    + now rewrite Hexit.
    + exact Hclocked.
    + split; [|exact Hexact].
      destruct Hclocked as [[Hpath _ _] _].
      eapply rt_trans; [exact Hreach|].
      now apply scalar_exact_board_silent_steps_reachable.
    + exact Hcontrols.
  - intro Hrequires.
    destruct Hmatch as (Hsource & Hbus_fetch & _).
    change (icache_byte_matches_ram
      (mem_write_bytes (sys_ram sys) pa_low
        (firstn (Z.to_nat first) (word_to_le_bytes (scalar_fp_access_width Fp64)
          (read_freg h src)))) (hart_icache trapped)).
    rewrite Hic.
    eapply (Hpreserve Hrequires).
    exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
      (sys_ram sys) fetch_txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys) ltac:(lia)
      Hcoherent Hsource Hbus_fetch)).
Qed.

Theorem scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_matcher
    initial_ram disk sectors :
  @scalar_exact_board_ram_outcome_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinv Hpmm Hadmit Hrun.
  destruct (scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_round true
    initial_ram disk sectors i sys h s waiting final final_mem trace Hinv Hpmm Hadmit Hrun)
    as (sys1 & h1 & observation & Hmem & Hround & Hcache).
  exists sys1, h1, observation.
  split; [exact Hmem|].
  destruct Hround as [Hsource Hobserved Hclocked [Hreach Hboundary] Hcontrols].
  constructor; try assumption.
  exact (conj Hreach (conj (Hcache eq_refl) Hboundary)).
Qed.

Theorem scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_repair_matcher
    initial_ram disk sectors :
  @scalar_exact_board_cache_repairable_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_repair_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinv Hpmm Hadmit Hrun.
  destruct (scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_round false
    initial_ram disk sectors i sys h s waiting final final_mem trace Hinv Hpmm Hadmit Hrun)
    as (sys1 & h1 & observation & Hmem & Hround & _).
  destruct (@scalar_exact_board_cache_repairable_round_relaxed SailFloatOps initial_ram disk sectors
    i sys h s waiting sys1 h1 final trace observation Hround)
    as (sys2 & h2 & _ & Hrepair & Hinv2 & Hmem2).
  exists sys1, h1, observation, sys2, h2.
  exact (conj Hmem (conj Hround (conj Hrepair (conj (eq_sym Hmem2) Hinv2)))).
Qed.

