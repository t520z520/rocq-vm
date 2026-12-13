(** * Source replay for a compressed FP load with a high translation fault *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailRun
  SailMacro
  SailPhysicalBus
  SailScalarPhysicalBus
  HartStateEquiv
  FenceEquiv
  PCBridge
  ClockBridge
  ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation
  SatpModePreservation
  Sv39EquivPmpScan
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaBoundary
  ScalarAccessFpLoadExecution
  BoundaryOutcomeAgreement
  SeqMacroOutcome.

From RocqVM.ISA Require Import Decode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro.
Open Scope Z_scope.
Import ListNotations.

From RocqVMProofs.SailEquiv Require Import ScalarAccessOrdinaryTrapHandler.

From RocqVMProofs.SailEquiv Require Import PmpEquiv
  Sv39EquivWalkBody
  ScalarAccessPaging
  ScalarAccessBoardExactPmaLoadTranslationContext
  ScalarAccessBoardExactPmaTwoFragmentRamLoadFault
  ScalarAccessBoardExactPmaTranslation
  ScalarAccessSourceTranslation.

Lemma scalar_exact_board_rvc_fp_split_load_high_translation_witness
    h rom ram fmt rs (imm : bv 12) first walk_low pa_low mid_tlb walk_high exc tlb1 ic1 :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let va_high := @add_vec_int 64 va first in
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  0 < first < width_bytes_Z w ->
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
    ST.returnM (first, width_bytes_Z w - first) ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb1 priv AccLoad va walk_low (TransOk pa_low mid_tlb) ->
  bus_txns_step bus walk_low ram ram ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccLoad pa_low (Z.to_nat first) pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low (Z.to_nat first) = true ->
  translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransFault exc) ->
  bus_txns_step bus walk_high ram ram ->
  forall entry,
    let postfetch := set_icache (set_tlb h tlb1) ic1 in
    let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb1 entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    exists body tlb2 exception data_txns t_read,
      (exists reads_low, data_txns = (walk_low ++ reads_low) ++ walk_high) /\
      scalar_address_exception exc exception /\
      load_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w data_txns
        (LoadFault exc va_high tlb2) /\
      bus_txns_step bus data_txns ram ram /\
      Forall scalar_ram_load_store_success data_txns /\
      R_hart (set_tlb postfetch tlb2) body /\
      R_scalar_direct_translation_cache tlb2 body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle
        (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
        (entry, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception va_high, sail_pc body)))
        (body, mem) t_read.
Proof.
  intros board cfg handle mem bus cs priv eff w va va_high Hpaging Hsatp Hlegal
    Hbounds Hsplit Hpaged Hsource_low Hwalk_low Hallow_low Hrange_low Hsource_high Hwalk_high.
  intros entry postfetch ai Hpostfetch Hentry_cache Hentry_controls.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_paging_registers_from_hart postfetch entry eff Hpostfetch Hpaging Hsatp)
    as Hdata_paging.
  pose proof Hentry_controls as Hentry_sv39.
  destruct Hentry_controls as [Hentry_pma Hentry_htif Hentry_ukte Hentry_sse Hentry_pbmt].
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg postfetch entry rom ram
    AccLoad va walk_low pa_low mid_tlb Hpostfetch Hentry_cache Hdata_paging Sv39PermLoad
    (fun _ => Hentry_ukte) Hentry_sse Hentry_pbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va entry ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 entry Hsize Hentry_pma)
      (R_hart_pmp _ _ Hpostfetch) Hlegal Hentry_htif) Hsource_low Hwalk_low)
    as (mid & t_low & Hrun_low & Hproject_low & Hdata & Hdata_cache & Hdata_frame).
  pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 entry mid
    Hdata_frame Hentry_sv39) as Hmid_controls.
  destruct (scalar_exact_board_load_translation_fault_context (set_tlb postfetch mid_tlb) mid rom ram va_high
    walk_high exc Hdata Hdata_cache Hmid_controls Hpaging Hsatp Hlegal Hsource_high Hwalk_high)
    as (exception & t_high & Hkind & Hrun_high & Hproject_high).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff entry Hdata_paging) as [t_page Hpage].
  rewrite Hpaged in Hpage.
  destruct (scalar_exact_board_two_fragment_load_high_translation_fault
    0x80000000 cs priv tlb1 mid_tlb entry mid rom ram va pa_low w first ai exc exception
    walk_low walk_high t_page t_low t_high Hsize Hbounds Hsplit Hpaged eq_refl
    Hpage Hsource_low Hwalk_low Hrun_low
    (scalar_exact_board_sv39_pma _ _ Hmid_controls)
    (scalar_exact_board_sv39_htif _ _ Hmid_controls)
    (R_hart_pmp _ _ Hdata) Hlegal Hallow_low Hrange_low Hsource_high Hwalk_high Hkind Hrun_high)
    as (reads_low & t_canonical & _ & Hload_empty & Hdata_bus & Hdata_safe & _ & Hcanonical_read).
  exists mid, mid_tlb, exception, ((walk_low ++ reads_low) ++ walk_high), t_canonical.
  cbn zeta.
  split; [now exists reads_low|].
  exact (conj Hkind (conj Hload_empty (conj Hdata_bus (conj Hdata_safe
    (conj Hdata (conj Hdata_cache (conj Hdata_frame Hcanonical_read))))))).
Qed.

From RocqVMProofs.SailEquiv Require Import
  MacroSchedule SailMacroOutcome ScalarAccessBoardExactPmaRvcFpLoadVirtualFault
  ScalarAccessBoardExactPmaKnownCompressedSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaFetchCoherence
  ICacheBoundary
  ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessRvcFpEnabledDecode.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_rvc_fp_split_load_high_translation_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs rd (imm : bv 12) first pa_low mid_tlb exc walk_low walk_high,
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    decode16 half = Some (I_FLoad Fp64 rd rs (sext64 imm)) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    translation_active cs eff = true /\
    0 < first < 8 /\
    @Sail.split_on_page_boundary 64 va 8 = ST.returnM (first, 8 - first) /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_low (Z.to_nat first) pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low (Z.to_nat first) = true /\
    translate_addr_direct cfg cs mid_tlb priv AccLoad (@add_vec_int 64 va first) walk_high (TransFault exc) /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys).

Definition scalar_exact_board_source_rvc_fp_split_load_high_translation_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_rvc_fp_split_load_high_translation_fault_case sys h.

Theorem scalar_exact_board_source_rvc_fp_split_load_high_translation_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_split_load_high_translation_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros [(Hreach & Hcoherent & Hboundary) HpmmM] Hexit Htick Hcase Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase
    as (Hwait & Hnone & Hfs & half & fetch_txns & tlb & ic & rs & rd & imm
      & first & pa_low & mid_tlb & exc & walk_low & walk_high
      & Hfetch & Hbus & Hdecode16 & Hactive & Hfirst & Hsplit
      & Hlow & Hallow & Hrange & Hhigh & Hwalk_low & Hwalk_high).
  destruct (scalar_exact_board_sampled_compressed_fetch_match_known_schedule
    sys h s fetch_txns half tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  destruct (scalar_exact_board_fetched_rvc_fp_load_decode sys h s _ _ tlb fetched t_fetch
    half rd rs imm Hboundary Hmatch Hfs Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  set (va_high := @add_vec_int 64 (bv_add (read_xreg h rs) (sext64 imm)) first) in *.
  pose proof (scalar_exact_board_rvc_fp_split_load_high_translation_witness
    h (sys_rom sys) (sys_ram sys) Fp64 rs imm first walk_low pa_low mid_tlb walk_high exc tlb ic
    Hpaging Hsatp Hpmp Hfirst Hsplit Hactive Hlow Hwalk_low Hallow Hrange Hhigh Hwalk_high)
    as Hcanonical.
  destruct (@scalar_exact_board_rvc_fp_load_from_virtual_fault SailFloatOps
    sys h s (input_step_no i) half Fp64 rs rd imm compressed exc va_high
    (fun data_txns => exists reads_low, data_txns = (walk_low ++ reads_low) ++ walk_high)
    tlb ic fetch_txns fetched t_fetch waiting final final_mem trace
    Hdecode16 HC Hdecode Hexecute Hfs Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp
    (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccLoad) (fun _ => HpmmM))
    Hcanonical Hepc Hsd (fun _ => conj (fun _ => Hgva) (Hvec (exception_code exc))) Hfixed)
    as (trapped & data_txns & Hobserved & _ & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
  set (obs := mkHartMacroObservation (HTrap false (exception_code exc) va_high) (fetch_txns ++ data_txns)).
  exists sys_final, trapped, obs.
  split; [exact Hmem|].
  split.
  - split.
    + split.
      * destruct Hclocked as [[Hpath _ _] _].
        eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * split; [|exact Hexact].
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
        rewrite Hic.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) fetch_txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hfetch Hbus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split.
      * left. exact Hlabel.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_rvc_fp_split_load_high_translation_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_split_load_high_translation_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_rvc_fp_split_load_high_translation_fault_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
