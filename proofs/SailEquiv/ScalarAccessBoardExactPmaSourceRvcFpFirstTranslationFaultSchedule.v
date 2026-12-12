(** Source-only replay for a compressed FP load whose first translation faults. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome SailBoardInputs MacroSchedule
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv FenceEquiv PCBridge ClockBridge
  ScalarAccessDirectTranslationCache ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaBoundary
  ScalarAccessFpLoadExecution BoundaryOutcomeAgreement SeqMacroOutcome
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessOrdinaryTrapHandler
  PmpEquiv Sv39EquivWalkBody ScalarAccessPaging ScalarAccessBoardExactPmaLoadTranslationContext
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowFault ScalarAccessBoardExactPmaTranslation
  ScalarAccessSourceTranslation ScalarAccessVirtualTranslationFault ScalarAccessBoardSourceTranslationFault ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaFpLoadFirstTranslationFault ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaFetchCoherence
  ICacheBoundary ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardExactPmaKnownCompressedSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaRvcFpLoadVirtualFault
  ScalarAccessRvcFpEnabledDecode.

Open Scope Z_scope.
Import ListNotations.

Local Definition rvc_first_board := sail_rva20s64_board_config 0x80000000.
Local Definition rvc_first_cfg := board_to_platform_cfg rvc_first_board 0.
Local Definition rvc_first_handle := sail_scalar_physical_effects rvc_first_board.
Local Definition rvc_first_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition rvc_first_bus := ram_bus_step (vb_ram_base rvc_first_board) (vb_ram_size rvc_first_board).

Definition scalar_exact_board_source_rvc_fp_first_translation_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs rvc_first_board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs rd (imm : bv 12) exc walk,
    fetch_instr_direct rvc_first_cfg h fetch_txns
      (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step rvc_first_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    decode16 half = Some (I_FLoad Fp64 rd rs (sext64 imm)) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    (scalar_virtual_ranges (translation_active cs eff) va W8 = [(va, width_bytes W8)] \/
      (translation_active cs eff = true /\ exists first, 0 < first < 8 /\
        @Sail.split_on_page_boundary 64 va 8 = ST.returnM (first, 8 - first))) /\
    translate_addr_direct rvc_first_cfg cs tlb priv AccLoad va walk (TransFault exc) /\
    bus_txns_step rvc_first_bus walk (sys_ram sys) (sys_ram sys).

Definition scalar_exact_board_source_rvc_fp_first_translation_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = rvc_first_memory sys ->
    scalar_exact_board_source_rvc_fp_first_translation_fault_case sys h.

Theorem scalar_exact_board_rvc_fp_first_translation_fault_witness
    h rom ram rs (imm : bv 12) exc walk tlb1 ic1 :
  let board := rvc_first_board in
  let cfg := rvc_first_cfg in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let w := scalar_fp_access_width Fp64 in
  let postfetch := set_icache (set_tlb h tlb1) ic1 in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] \/
    (translation_active cs eff = true /\ exists first, 0 < first < width_bytes_Z w /\
      @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
        ST.returnM (first, width_bytes_Z w - first))) ->
  translate_addr_direct cfg cs tlb1 priv AccLoad va walk (TransFault exc) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  forall entry, R_hart postfetch entry ->
  R_scalar_direct_translation_cache tlb1 entry ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  exists body tlb2 exception data_txns t_read,
    (exists reads, data_txns = walk ++ reads) /\
    scalar_address_exception exc exception /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w data_txns
      (LoadFault exc va tlb2) /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) data_txns ram ram /\
    Forall scalar_ram_load_store_success data_txns /\
    R_hart (set_tlb postfetch tlb2) body /\
    R_scalar_direct_translation_cache tlb2 body /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run (sail_scalar_physical_effects board)
        (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
        (entry, mem)
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception va, sail_pc body))) (body, mem) t_read.
Proof.
  intros board cfg mem cs priv eff va w postfetch ai Hpaging Hsatp Hlegal Hgeometry Hsource Hbus.
  intros entry Hentry Hcache Hcontrols.
  pose proof (scalar_paging_registers_from_hart postfetch entry eff Hentry Hpaging Hsatp)
    as Hdata_paging.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff entry Hdata_paging)
    as (t_page & Hpage).
  destruct (scalar_exact_board_load_translation_fault_context postfetch entry rom ram va walk exc
    Hentry Hcache Hcontrols Hpaging Hsatp Hlegal Hsource Hbus)
    as (exception & t_walk & Hkind & Htranslate & _).
  destruct Hgeometry as [Hsingle | (Hpaged & first & Hfirst & Hsplit)].
  - pose proof (scalar_address_exception_outcome exc exception va Hkind) as Hlabel.
    destruct (scalar_virtual_load_translation_fault_agrees board cfg translate_addr_direct cs priv [] tlb1
      entry mem entry mem va w ai walk exc (scalar_address_exception_context exception va)
      t_page t_walk (or_intror eq_refl) Hsingle Hsource Hlabel Hpage Htranslate)
      as (t_read & Hload & _ & Hread).
    exists entry, tlb1, exception, walk, t_read. cbn zeta.
    split; [exists []; now rewrite app_nil_r|].
    split; [exact Hkind|]. split; [exact Hload|]. split; [exact Hbus|].
    split.
    + exact (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb1
        priv AccLoad va walk exc ram ltac:(lia) Hsource Hbus).
    + split; [exact Hentry|]. split; [exact Hcache|]. split.
      * intros r Hneq. reflexivity.
      * exact Hread.
  - rewrite Hpaged in Hpage.
    destruct (scalar_exact_board_two_fragment_load_low_translation_fault postfetch entry rom ram va w
      first ai exc walk t_page Hentry Hcache Hcontrols Hpaging Hsatp Hlegal Hfirst Hsplit Hpaged
      eq_refl Hpage Hsource Hbus)
      as (exception2 & pre & low_walk & low_trap & Hkind2 & Hranges2 & Hload2 & Hsafe2 & Hptw2 & Hread2).
    exists entry, tlb1, exception2, walk, (pre ++ t_page ++ (low_walk ++ low_trap)). cbn zeta.
    split; [exists []; now rewrite app_nil_r|].
    split; [exact Hkind2|]. split; [exact Hload2|]. split; [exact Hbus|].
    split; [exact Hsafe2|]. split; [exact Hentry|]. split; [exact Hcache|]. split.
    + intros r Hneq. reflexivity.
    + exact Hread2.
Qed.

Theorem scalar_exact_board_source_rvc_fp_first_translation_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_first_translation_fault_case sys h ->
  sail_macro_step rvc_first_handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (rvc_first_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = rvc_first_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome rvc_first_handle (input_step_no i) (input_exit_wait i)
      s (rvc_first_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros [(Hreach & Hcoherent & Hboundary) HpmmM] Hexit Htick Hcase Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (rvc_first_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase as (Hwait & Hnone & Hfp & half & fetch_txns & tlb & ic & rs & rd & imm
    & exc & walk & Hfetch & Hbus & Hdecode16 & Hgeometry & Hfault & Hwalk).
  destruct (scalar_exact_board_sampled_compressed_fetch_match_known_schedule
    sys h s fetch_txns half tlb ic (sys_ram sys) Hboundary Hpaging Hsatp Hpmp Hcoherent
    Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  destruct (scalar_exact_board_fetched_rvc_fp_load_decode sys h s _ _ tlb fetched t_fetch
    half rd rs imm Hboundary Hmatch Hfp Hdecode16)
    as (HC & compressed & Hdecode & Hexecute).
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  pose proof (scalar_exact_board_rvc_fp_first_translation_fault_witness
    h (sys_rom sys) (sys_ram sys) rs imm exc walk tlb ic Hpaging Hsatp Hpmp
    Hgeometry Hfault Hwalk) as Hcanonical.
  destruct (@scalar_exact_board_rvc_fp_load_from_virtual_fault SailFloatOps
    sys h s (input_step_no i) half Fp64 rs rd imm compressed exc va
    (fun data_txns => exists reads, data_txns = walk ++ reads)
    tlb ic fetch_txns fetched t_fetch waiting final final_mem trace
    Hdecode16 HC Hdecode Hexecute Hfp Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp
    (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccLoad) (fun _ => HpmmM))
    Hcanonical Hepc Hsd (fun _ => conj (fun _ => Hgva) (Hvec (exception_code exc))) Hfixed)
    as (trapped & data_txns & Hobserved & _ & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
  set (obs := mkHartMacroObservation (HTrap false (exception_code exc) va)
    (fetch_txns ++ data_txns)).
  exists sys_final, trapped, obs. split; [exact Hmem|]. split.
  - split.
    + split.
      * destruct Hclocked as [[Hpath _ _] _].
        eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * split; [|exact Hexact].
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
        rewrite Hic.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) fetch_txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys)
          ltac:(lia) Hcoherent Hfetch Hbus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split; [left; exact Hlabel|].
      destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_rvc_fp_first_translation_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_first_translation_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_rvc_fp_first_translation_fault_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
