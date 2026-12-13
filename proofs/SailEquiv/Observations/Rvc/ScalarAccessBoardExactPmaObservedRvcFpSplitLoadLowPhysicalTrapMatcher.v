(** * Observed compressed FP-load low-fragment physical-fault matcher *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpEnabledDecode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunBindInversion SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule PCBridge
  ClockBridge HartStateEquiv MachineRegisterEquiv PmpEquiv IrqEquivUpdateFull JumpAlignment ScalarAccessFpLoadExecution
  FenceEquiv
  ScalarAccessBoardExactPmaObservedCompressedTrapFetchFocused
  ScalarAccessBoardExactPmaObservedRvcFpLoadVirtualFault
  ScalarAccessBoardExactPmaFpSplitLoadLowPhysicalFault
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchMatch
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ICacheBoundary ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import ScalarAccessGeometry.
From RocqVMProofs.SailEquiv Require Import ScalarAccessDirectTranslationCache.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require Import ScalarAccessOrdinaryTrapHandler.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslation ScalarAccessPaging.
From RocqVMProofs.SailEquiv Require Import ScalarPagingProfilePreservation SatpModePreservation.
From RocqVMProofs.SailEquiv Require Import ScalarAccessFpLoadExecution ScalarAccessSourceTranslation.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.

Local Definition rvc_low_load_board := sail_rva20s64_board_config 0x80000000.
Local Definition rvc_low_load_cfg := board_to_platform_cfg rvc_low_load_board 0.
Local Definition rvc_low_load_handle := sail_scalar_physical_effects rvc_low_load_board.
Local Definition rvc_low_load_bus :=
  ram_bus_step (vb_ram_base rvc_low_load_board) (vb_ram_size rvc_low_load_board).
Local Definition rvc_low_load_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Lemma rvc_low_load_use_fixed_clock i s b waiting final final_mem trace :
  input_exit_wait i = false ->
  macro_ticks_once i ->
  sail_macro_step rvc_low_load_handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s b waiting final final_mem trace ->
  sail_macro_step rvc_low_load_handle (input_step_no i) false (fun _ => true)
    s b waiting final final_mem trace.
Proof.
  intros Hexit Htick Hrun. rewrite Hexit in Hrun.
  unfold sail_macro_step, sail_macro_program in *.
  apply sail_run_bind_decompose in Hrun.
  destruct Hrun as (result & middle & before & after & Hmain & Hclock & ->).
  eapply sail_run_bind; [exact Hmain|]. now rewrite Htick in Hclock.
Qed.

(** The callback identifies a compressed Fp64 load and its first-fragment
    translation/PMA-or-PMP denial after the served instruction fetch. *)
Definition scalar_exact_board_observed_rvc_fp_split_load_low_physical_trap_input
    i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  forall waiting final final_mem trace,
    sail_macro_step rvc_low_load_handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc cause target,
      sail_macro_observes_hart_outcome rvc_low_load_handle (input_step_no i)
        (input_exit_wait i) s mem waiting trace (HTrap false cause target) /\
      sail_macro_observation rvc_low_load_handle (input_step_no i) (input_exit_wait i)
        initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = true /\
      forall half, ST.instr_info_instbits info = bv_zero_extend 32 half ->
      forall sys h tlb ic txns fetched t_fetch,
        R_scalar_exact_board_boundary 0x80000000 sys h s ->
        mem = rvc_low_load_memory sys ->
        scalar_exact_board_fetch_match_witness h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) txns
          (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        exists rs rd (imm : bv 12) walk pa (pmp_fault : option paddr) final_tlb,
          decode16 half = Some (I_FLoad Fp64 rd rs (sext64 imm)) /\
          let va := bv_add (read_xreg h rs) (sext64 imm) in
          let first := 4096 - bv_unsigned va mod 4096 in
          let w := scalar_fp_access_width Fp64 in
          let cs := hart_csr h in
          let priv := hart_priv h in
          let eff := effective_priv cs priv AccLoad in
          0 < first < width_bytes_Z w /\
          @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
            ST.returnM (first, width_bytes_Z w - first) /\
          translation_active cs eff = true /\
          translate_addr_direct rvc_low_load_cfg cs tlb priv AccLoad va walk (TransOk pa final_tlb) /\
          bus_txns_step rvc_low_load_bus walk (sys_ram sys) (sys_ram sys) /\
          match pmp_fault with
          | Some fault =>
              sail_physical_byte_range (vb_ram_base rvc_low_load_board)
                (vb_ram_size rvc_low_load_board) pa (Z.to_nat first) = true /\
              scalar_first_denied
                (scalar_physical_checks cs eff AccLoad pa (Z.to_nat first) pma_ram_attrs) = Some fault
          | None => pma_check_range rvc_low_load_cfg pa first AccLoad false false = None
          end.

Theorem scalar_exact_board_observed_rvc_fp_split_load_low_physical_trap_matcher
    initial_ram disk sectors :
  @scalar_exact_board_ram_outcome_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_rvc_fp_split_load_low_physical_trap_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant HpmmM
    (Hexit & Htick & Hfs & Hadmit) Hrun.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  destruct (Hadmit waiting final final_mem trace Hrun)
    as (info & fault_priv & context & fault_pc & cause & target & Hobserved & Htyped
      & Hcompressed & Hroute).
  pose proof (rvc_low_load_use_fixed_clock
    i s (rvc_low_load_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite Hexit in Htyped, Hobserved.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches_focused
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace cause target
    (ST.Trap (fault_priv, context, fault_pc)) info Hinvariant Hfixed Hobserved
    Htyped Hcompressed)
    as (Hwait & half & txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & Hsafe).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s
    (input_step_no i) waiting final final_mem trace cause target Hboundary Hwait Hfixed Hobserved)
    as Hnone.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & _ & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct (Hroute half Hbits sys h tlb ic txns fetched t_fetch Hboundary eq_refl Hmatch)
    as (rs & rd & imm & walk & pa & pmp_fault & final_tlb
      & Hdecode16 & Hbounds & Hsplit & Hpaged
      & Hsource & Hwalk & Hdenied).
  destruct (scalar_exact_board_fetched_rvc_fp_load_decode sys h s _ _ tlb fetched t_fetch
    half rd rs imm Hboundary Hmatch Hfs Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (w := scalar_fp_access_width Fp64) in *.
  set (first := 4096 - bv_unsigned va mod 4096) in *.
  set (fault_va := match pmp_fault with
    | Some fault => scalar_fault_address va pa fault
    | None => va
    end) in *.
  assert (Hpositive : 0 < first).
  { unfold first. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
  assert (Hsplit_exact : @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
      ST.returnM (first, width_bytes_Z w - first)).
  { assert (Hwidth_range : 1 <= width_bytes_Z w <= 8)
      by (cbv [w scalar_fp_access_width width_bytes_Z width_bytes]; lia).
    pose proof (sail_scalar_page_split va (width_bytes_Z w) Hwidth_range) as Hpage.
    unfold scalar_first_page_bytes in Hpage. fold first in Hpage.
    now rewrite Z.min_r in Hpage by lia. }
  pose proof (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccLoad)
    (fun _ => HpmmM)) as Hmask.
  set (shape := fun data_txns : list BusTxn => exists reads, data_txns = walk ++ reads).
  set (postfetch := set_icache (set_tlb h tlb) ic).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv (effective_priv (hart_csr h) (hart_priv h) AccLoad);
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hcanonical : forall entry,
      R_hart postfetch entry ->
      R_scalar_direct_translation_cache tlb entry ->
      scalar_exact_board_sv39_controls 0x80000000 entry ->
      exists body tlb2 exception data_txns t_read,
        shape data_txns /\
        scalar_address_exception (ExcLoadAccessFault) exception /\
        load_scalar_using translate_addr_direct rvc_low_load_cfg (hart_csr h) (hart_priv h)
          [] tlb va w data_txns (LoadFault ExcLoadAccessFault fault_va tlb2) /\
        bus_txns_step rvc_low_load_bus data_txns (sys_ram sys) (sys_ram sys) /\
        Forall scalar_ram_load_store_success data_txns /\
        R_hart (set_tlb postfetch tlb2) body /\
        R_scalar_direct_translation_cache tlb2 body /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
        sail_run rvc_low_load_handle
          (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai
            false false false)
          (entry, rvc_low_load_memory sys)
          (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
            scalar_address_exception_context exception fault_va, sail_pc body)))
          (body, rvc_low_load_memory sys) t_read).
  { intros entry Hhart' Hcache' Hcontrols'.
    assert (Hpaging' : hart_scalar_paging_profile postfetch).
    { unfold hart_scalar_paging_profile in *. cbn [set_icache set_tlb]. exact Hpaging. }
    assert (Hsatp' : hart_satp_mode_legal postfetch).
    { unfold hart_satp_mode_legal. cbn [set_icache set_tlb]. exact Hsatp. }
    destruct (scalar_exact_board_fp_split_load_low_physical_fault_from_walks
      postfetch entry (sys_rom sys) (sys_ram sys) Fp64 va pa pmp_fault first walk final_tlb
      Hhart' Hcache' Hpaging' Hsatp' Hcontrols' Hpmp Hbounds Hsplit_exact Hpaged
      Hsource Hwalk Hdenied)
      as (translated & reads & data_trace & Hload & Hbus & Hsafe_body & Htranslated
        & Htranslated_cache & Hframe & Hvirtual).
    exists translated, final_tlb, (ST.E_Load_Access_Fault tt), (walk ++ reads), data_trace.
    cbn zeta. split; [now exists reads|]. split; [constructor|].
      exact (conj Hload (conj Hbus (conj Hsafe_body
      (conj Htranslated (conj Htranslated_cache (conj Hframe Hvirtual)))))). }
  assert (Hactive : translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccLoad) = true) by exact Hpaged.
  destruct (@scalar_exact_board_observed_rvc_fp_load_from_virtual_fault SailFloatOps
    sys h s (input_step_no i) half Fp64 rs rd imm compressed ExcLoadAccessFault fault_va shape
    tlb ic txns fetched t_fetch waiting final final_mem trace cause target
    Hdecode16 HC Hdecode Hexecute Hfs Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp Hmask
    Hcanonical Hepc Hsd (fun exc' _ => conj (fun _ => Hgva) (Hvec (exception_code exc')))
    Hfixed Hobserved)
    as (trapped & data_txns & Hcause & Htarget & (reads & Hshape) & Hlabel & Hwaiting
      & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  subst data_txns.
  assert (Hfinal_ram : sys_ram (scalar_source_board_tick
      (scalar_source_board trapped sys (sys_ram sys))) = sys_ram sys) by reflexivity.
  assert (Hbus_alias : rvc_low_load_bus = ScalarAccessBoardExactPmaRamOutcomeSchedule.bus).
  { unfold rvc_low_load_bus, ScalarAccessBoardExactPmaRamOutcomeSchedule.bus,
      ScalarAccessBoardExactPmaRamOutcomeSchedule.board. reflexivity. }
  exists (scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))), trapped,
    (mkHartMacroObservation (HTrap false cause target) (txns ++ (walk ++ reads))).
  split; [exact Hmem|]. constructor.
  - unfold ScalarAccessBoardExactPmaRamOutcomeSchedule.cfg,
      ScalarAccessBoardExactPmaRamOutcomeSchedule.board.
    replace (ram_bus_step (vb_ram_base (sail_rva20s64_board_config 0x80000000))
        (vb_ram_size (sail_rva20s64_board_config 0x80000000)))
      with ScalarAccessBoardExactPmaRamOutcomeSchedule.bus in Hlabel
      by (unfold ScalarAccessBoardExactPmaRamOutcomeSchedule.bus,
          ScalarAccessBoardExactPmaRamOutcomeSchedule.board; reflexivity).
    rewrite Hfinal_ram. exact Hlabel.
  - rewrite Hexit. exact Hobserved.
  - exact Hclocked.
  - split.
    + destruct Hclocked as [[Hpath _ _] _].
      eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
    + split; [|exact Hexact].
      destruct Hmatch as (Hsource_fetch & Hbus_fetch & _).
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
      rewrite Hic.
      exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
        (sys_ram sys) txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys)
        ltac:(lia) Hcoherent Hsource_fetch Hbus_fetch)).
  - exact Hcontrols.
Qed.
