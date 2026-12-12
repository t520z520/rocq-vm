(** * Observed compressed paged misaligned-singleton FP-store physical-fault matcher *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode.
From RocqVM.ISA Require Import PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunBindInversion SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  ClockBridge HartStateEquiv MachineRegisterEquiv IrqEquivUpdateFull JumpAlignment ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaObservedCompressedTrapFetchFocused
  ScalarAccessBoardExactPmaObservedRvcFpSplitStoreHighPhysicalTrap
  ScalarAccessRvcFpEnabledDecode
  ScalarAccessBoardExactPmaFpMisalignedStoreFirstPhysicalFault ScalarAccessFpStoreExecution
  ScalarAccessGeometry ScalarAccessAlignedSource MemComposition ScalarPagingProfilePreservation ScalarAccessPaging ScalarAccessBoardControls
  ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchMatch
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessOrdinaryTrapHandler
  ICacheBoundary ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.

Local Definition rvc_singleton_store_trap_board := sail_rva20s64_board_config 0x80000000.
Local Definition rvc_singleton_store_trap_cfg := board_to_platform_cfg rvc_singleton_store_trap_board 0.
Local Definition rvc_singleton_store_trap_handle := sail_scalar_physical_effects rvc_singleton_store_trap_board.
Local Definition rvc_singleton_store_trap_bus :=
  ram_bus_step (vb_ram_base rvc_singleton_store_trap_board) (vb_ram_size rvc_singleton_store_trap_board).
Local Definition rvc_singleton_store_trap_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Lemma rvc_singleton_store_trap_use_fixed_clock i s b waiting final final_mem trace :
  input_exit_wait i = false ->
  macro_ticks_once i ->
  sail_macro_step rvc_singleton_store_trap_handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s b waiting final final_mem trace ->
  sail_macro_step rvc_singleton_store_trap_handle (input_step_no i) false (fun _ => true)
    s b waiting final final_mem trace.
Proof.
  intros Hexit Htick Hrun. rewrite Hexit in Hrun.
  unfold sail_macro_step, sail_macro_program in *.
  apply sail_run_bind_decompose in Hrun.
  destruct Hrun as (result & middle & before & after & Hmain & Hclock & ->).
  eapply sail_run_bind; [exact Hmain|]. now rewrite Htick in Hclock.
Qed.

(** The callback gives the compressed decode and singleton physical protection failure after the
    concrete served fetch is known. *)
Definition scalar_exact_board_observed_rvc_fp_singleton_store_physical_trap_input
    i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  forall waiting final final_mem trace,
    sail_macro_step rvc_singleton_store_trap_handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc cause target,
      sail_macro_observes_hart_outcome rvc_singleton_store_trap_handle (input_step_no i)
        (input_exit_wait i) s mem waiting trace (HTrap false cause target) /\
      sail_macro_observation rvc_singleton_store_trap_handle (input_step_no i) (input_exit_wait i)
        initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = true /\
      forall half, ST.instr_info_instbits info = bv_zero_extend 32 half ->
      forall sys h tlb ic txns fetched t_fetch,
        R_scalar_exact_board_boundary 0x80000000 sys h s ->
        mem = rvc_singleton_store_trap_memory sys ->
          scalar_exact_board_fetch_match_witness h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) txns
          (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        exists rs src (imm : bv 12),
          decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
          let w := scalar_fp_access_width Fp64 in
          let va := bv_add (read_xreg h rs) (sext64 imm) in
          let cs := hart_csr h in
          let priv := hart_priv h in
          let eff := effective_priv cs priv AccStore in
          is_aligned va w = false /\
          scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] /\
          exists walk pa pmp_fault final_tlb,
            translate_addr_direct rvc_singleton_store_trap_cfg cs tlb priv AccStore va walk
              (TransOk pa final_tlb) /\
            bus_txns_step rvc_singleton_store_trap_bus walk (sys_ram sys) (sys_ram sys) /\
            match pmp_fault with
            | Some fault =>
                sail_physical_byte_range (vb_ram_base rvc_singleton_store_trap_board)
                  (vb_ram_size rvc_singleton_store_trap_board) pa (width_bytes w) = true /\
                scalar_first_denied
                  (scalar_physical_checks cs eff AccStore pa (width_bytes w) pma_ram_attrs) = Some fault
            | None => pma_check_range rvc_singleton_store_trap_cfg pa (width_bytes_Z w)
                AccStore false false = None
            end.



Theorem scalar_exact_board_observed_rvc_fp_singleton_store_physical_trap_matcher
    initial_ram disk sectors :
  @scalar_exact_board_ram_outcome_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_rvc_fp_singleton_store_physical_trap_input.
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
  pose proof (rvc_singleton_store_trap_use_fixed_clock
    i s (rvc_singleton_store_trap_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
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
    as (rs & src & imm & Hdecode16 & Halign & Hsingle
      & walk & pa & pmp_fault & final_tlb & Htranslation & Hwalk & Hdenied).
  destruct (scalar_exact_board_fetched_rvc_fp_store_decode sys h s txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb ic) tlb fetched t_fetch half rs src imm
    Hboundary Hmatch Hfs Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (w := scalar_fp_access_width Fp64) in *.
  set (fp_value := read_freg h src).
  assert (Hplan : (translation_active (hart_csr h)
      (effective_priv (hart_csr h) (hart_priv h) AccStore) = true /\
      0 < width_bytes_Z w < width_bytes_Z w /\
      @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
        ST.returnM (width_bytes_Z w, 0)) \/
      (width_bytes_Z w = width_bytes_Z w /\
        scalar_virtual_ranges
          (translation_active (hart_csr h)
            (effective_priv (hart_csr h) (hart_priv h) AccStore)) va w =
          [(va, width_bytes w)])).
  { right. exact (conj eq_refl Hsingle). }
  destruct (@scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap
    SailFloatOps sys h s (input_step_no i) half Fp64 rs src imm
    0 [] pa tlb walk pa pmp_fault final_tlb tlb ic txns fetched compressed t_fetch
    waiting final final_mem trace cause target
    Hdecode16 HC Hdecode Hexecute Hfs Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp
    (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccStore) (fun _ => HpmmM))
    ltac:(intros entry postfetch Hentry Hcache Hcontrols;
      assert (Hcs : hart_csr postfetch = hart_csr h) by
        (unfold postfetch; cbn [set_icache set_tlb]; reflexivity);
      assert (Hpriv : hart_priv postfetch = hart_priv h) by
        (unfold postfetch; cbn [set_icache set_tlb]; reflexivity);
      rewrite <- Hcs, <- Hpriv in Hplan, Htranslation, Hdenied;
      destruct (scalar_exact_board_fp_misaligned_store_first_physical_fault_from_walks
        postfetch final_tlb entry (sys_rom sys) (sys_ram sys) va pa pmp_fault
        Fp64 (width_bytes_Z w) fp_value walk
        Hentry Hcache Hpaging Hsatp Hpmp Hcontrols Halign Hplan Htranslation Hwalk Hdenied)
        as (body & t_write & Hdata & Hdata_cache & Hframe & Hstore & Hbus & Hsafe_data & Hvirtual);
      exists body, (ST.E_SAMO_Access_Fault tt), t_write;
      cbn zeta;
      rewrite !sail_scalar_address_offset, !bv_add_Z_0;
      cbn [Z.to_nat firstn sbuf_enqueue_bytes_aux scalar_drain_txns app mem_write_bytes];
      split; [exact Hdata|]; split; [exact Hdata_cache|]; split; [exact Hframe|];
      split; [constructor|];
      exact (conj Hstore (conj Hbus (conj Hsafe_data Hvirtual))))
    Hepc Hsd (fun exc' _ => conj (fun _ => Hgva) (Hvec (exception_code exc'))) Hfixed Hobserved)
    as (trapped & _ & _ & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  exists (scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))), trapped,
      (mkHartMacroObservation (HTrap false cause target)
        (txns ++ [] ++ scalar_drain_txns
          (sbuf_enqueue_bytes_aux pa
            (firstn (Z.to_nat 0)
              (word_to_le_bytes (scalar_fp_access_width Fp64) (read_freg h src)))) ++ walk)).
    split; [exact Hmem|]. constructor.
    + exact Hlabel.
    + now rewrite Hexit.
    + exact Hclocked.
    + split.
      * destruct Hclocked as [[Hpath _ _] _].
        eapply rt_trans; [exact Hreach|].
        now apply scalar_exact_board_silent_steps_reachable.
      * split; [|exact Hexact].
        destruct Hmatch as (Hsource & Hbus & _).
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
        rewrite Hic.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hsource Hbus)).
    + exact Hcontrols.
Qed.
