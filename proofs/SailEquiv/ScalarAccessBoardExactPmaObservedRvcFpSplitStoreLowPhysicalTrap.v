(** * Observed compressed FP-store low-fragment physical-fault matcher *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunBindInversion SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule PCBridge
  ClockBridge HartStateEquiv MachineRegisterEquiv PmpEquiv IrqEquivUpdateFull JumpAlignment
  ScalarAccessRvcFpEnabledDecode
  ScalarAccessFpStoreExecution ScalarAccessFpLoadExecution FenceEquiv
  ScalarAccessBoardExactPmaObservedCompressedTrapFetchFocused
  ScalarAccessExecuteStore
  ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaObservedRvcFpSplitStoreHighPhysicalTrap
  ScalarAccessBoardExactPmaFpMisalignedStoreFirstPhysicalFault
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaBoundary ScalarAccessBoardControls
  ScalarAccessBoardExactPmaFetchMatch ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ICacheBoundary ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation ScalarAccessSourceTranslation
  ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaTranslation ScalarAccessGeometry
  ScalarAccessVirtualRead.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.

Local Definition rvc_low_store_board := sail_rva20s64_board_config 0x80000000.
Local Definition rvc_low_store_cfg := board_to_platform_cfg rvc_low_store_board 0.
Local Definition rvc_low_store_handle := sail_scalar_physical_effects rvc_low_store_board.
Local Definition rvc_low_store_bus :=
  ram_bus_step (vb_ram_base rvc_low_store_board) (vb_ram_size rvc_low_store_board).
Local Definition rvc_low_store_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Lemma rvc_low_store_use_fixed_clock i s b waiting final final_mem trace :
  input_exit_wait i = false -> macro_ticks_once i ->
  sail_macro_step rvc_low_store_handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s b waiting final final_mem trace ->
  sail_macro_step rvc_low_store_handle (input_step_no i) false (fun _ => true)
    s b waiting final final_mem trace.
Proof.
  intros Hexit Htick Hrun. rewrite Hexit in Hrun.
  unfold sail_macro_step, sail_macro_program in *.
  apply sail_run_bind_decompose in Hrun.
  destruct Hrun as (result & middle & before & after & Hmain & Hclock & ->).
  eapply sail_run_bind; [exact Hmain|]. now rewrite Htick in Hclock.
Qed.

(** Admission identifies the actual compressed store and its first translated
    fragment.  The observer core below reuses the generic high-store RVC
    execution pipeline with an empty synthetic low fragment; the actual walk
    and first-fragment PMP/PMA denial are supplied to its body callback. *)
Definition scalar_exact_board_observed_rvc_fp_split_store_low_physical_trap_input
    i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  forall waiting final final_mem trace,
    sail_macro_step rvc_low_store_handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc cause target,
      sail_macro_observes_hart_outcome rvc_low_store_handle (input_step_no i)
        (input_exit_wait i) s mem waiting trace (HTrap false cause target) /\
      sail_macro_observation rvc_low_store_handle (input_step_no i) (input_exit_wait i)
        initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = true /\
      forall half, ST.instr_info_instbits info = bv_zero_extend 32 half ->
      forall sys h tlb ic fetch_txns fetched t_fetch,
        R_scalar_exact_board_boundary 0x80000000 sys h s ->
        mem = rvc_low_store_memory sys ->
        scalar_exact_board_fetch_match_witness h
          (sample_retirement_state (sail_mip_before_callback s)) (sys_rom sys) (sys_ram sys)
          fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        exists rs src (imm : bv 12) first walk pa (pmp_fault : option paddr) final_tlb,
          decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
          let va := bv_add (read_xreg h rs) (sext64 imm) in
          let w := scalar_fp_access_width Fp64 in
          let cs := hart_csr h in
          let priv := hart_priv h in
          let eff := effective_priv cs priv AccStore in
          is_aligned va w = false /\
          0 < first < width_bytes_Z w /\
          @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
            ST.returnM (first, width_bytes_Z w - first) /\
          translation_active cs eff = true /\
          translate_addr_direct rvc_low_store_cfg cs tlb priv AccStore va walk
            (TransOk pa final_tlb) /\
          bus_txns_step rvc_low_store_bus walk (sys_ram sys) (sys_ram sys) /\
          match pmp_fault with
          | Some fault =>
              sail_physical_byte_range (vb_ram_base rvc_low_store_board)
                (vb_ram_size rvc_low_store_board) pa (Z.to_nat first) = true /\
              scalar_first_denied
                (scalar_physical_checks cs eff AccStore pa (Z.to_nat first) pma_ram_attrs) = Some fault
          | None => pma_check_range rvc_low_store_cfg pa first AccStore false false = None
          end /\
          cause = exception_code ExcStoreAccessFault /\
          target = match pmp_fault with
            | Some fault => scalar_fault_address va pa fault
            | None => va
            end.

Theorem scalar_exact_board_observed_rvc_fp_split_store_low_physical_trap_matcher
    initial_ram disk sectors :
  @scalar_exact_board_ram_outcome_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_rvc_fp_split_store_low_physical_trap_input.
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
  pose proof (rvc_low_store_use_fixed_clock i s (rvc_low_store_memory sys)
    waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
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
  destruct Hroute as (rs & src & imm & first & walk & pa & pmp_fault & final_tlb
    & Hdecode16 & Halign & Hbounds & Hsplit & Hactive
    & Hwalk & Hbus & Hdenied & Hcause & Htarget).
  destruct (scalar_exact_board_fetched_rvc_fp_store_decode sys h s fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb ic) tlb fetched t_fetch half rs src imm
    Hboundary Hmatch Hfs Hdecode16) as (HC & compressed' & Hdecode & Hexecute).
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (core_fault_va := match pmp_fault with
    | Some fault => scalar_fault_address (@add_vec_int 64 va 0) pa fault
    | None => @add_vec_int 64 va 0
    end) in *.
  pose proof (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccStore)
    (fun _ => HpmmM)) as Hmask.
  set (postfetch := set_icache (set_tlb h tlb) ic).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv
      (effective_priv (hart_csr h) (hart_priv h) AccStore);
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hplan :
      (translation_active (hart_csr h)
        (effective_priv (hart_csr h) (hart_priv h) AccStore) = true /\
       0 < first < width_bytes_Z (scalar_fp_access_width Fp64) /\
       @Sail.split_on_page_boundary 64 va (width_bytes_Z (scalar_fp_access_width Fp64)) =
         ST.returnM (first, width_bytes_Z (scalar_fp_access_width Fp64) - first)) \/
      (first = width_bytes_Z (scalar_fp_access_width Fp64) /\
       scalar_virtual_ranges true va (scalar_fp_access_width Fp64) =
         [(va, width_bytes (scalar_fp_access_width Fp64))])).
  { left. split; [exact Hactive|]. split; assumption. }
  assert (Hram : mem_write_bytes (sys_ram sys) pa [] = sys_ram sys).
  { cbn [mem_write_bytes]. reflexivity. }
  assert (Hdataeq : [] ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa []) ++ walk = walk).
  { cbn [sbuf_enqueue_bytes_aux scalar_drain_txns]. reflexivity. }
  assert (Hprovide : forall entry,
      R_hart postfetch entry ->
      R_scalar_direct_translation_cache tlb entry ->
      scalar_exact_board_sv39_controls 0x80000000 entry ->
      exists body exception t_write,
        R_hart (set_tlb postfetch final_tlb) body /\
        R_scalar_direct_translation_cache final_tlb body /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
        scalar_address_exception ExcStoreAccessFault exception /\
        store_scalar_using translate_addr_direct rvc_low_store_cfg (hart_csr h) (hart_priv h)
          [] tlb va (scalar_fp_access_width Fp64)
          (word_to_le_bytes (scalar_fp_access_width Fp64) (read_freg h src)) walk
          (StoreFault ExcStoreAccessFault core_fault_va [] final_tlb) /\
        bus_txns_step rvc_low_store_bus walk (sys_ram sys) (sys_ram sys) /\
        Forall scalar_ram_load_store_success walk /\
        sail_run rvc_low_store_handle
          (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z (scalar_fp_access_width Fp64))
            (scalar_store_payload (scalar_fp_access_width Fp64) (read_freg h src))
            (ST.Store ST.Data) ai false false false)
          (entry, rvc_low_store_memory sys)
          (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
            scalar_address_exception_context exception core_fault_va, sail_pc body)))
          (body, rvc_low_store_memory sys) t_write).
  { intros entry Hentry Hcache Hcontrols.
    assert (Hpaging' : hart_scalar_paging_profile postfetch).
    { unfold hart_scalar_paging_profile in *. cbn [set_icache set_tlb]. exact Hpaging. }
    assert (Hsatp' : hart_satp_mode_legal postfetch).
    { unfold hart_satp_mode_legal. cbn [set_icache set_tlb]. exact Hsatp. }
    assert (Hplan' :
      (translation_active (hart_csr postfetch)
        (effective_priv (hart_csr postfetch) (hart_priv postfetch) AccStore) = true /\
       0 < first < width_bytes_Z (scalar_fp_access_width Fp64) /\
       @Sail.split_on_page_boundary 64 va (width_bytes_Z (scalar_fp_access_width Fp64)) =
         ST.returnM (first, width_bytes_Z (scalar_fp_access_width Fp64) - first))).
    { destruct Hplan as [Hsplitplan|Hsingle].
      - destruct Hsplitplan as (Hactive' & Hbounds' & Hsplit').
        change (hart_csr h) with (hart_csr postfetch) in Hactive'.
        change (hart_priv h) with (hart_priv postfetch) in Hactive'.
        exact (conj Hactive' (conj Hbounds' Hsplit')).
      - lia. }
    destruct (scalar_exact_board_fp_misaligned_store_first_physical_fault_from_walks
      postfetch final_tlb entry (sys_rom sys) (sys_ram sys) va pa pmp_fault Fp64 first
      (read_freg h src) walk Hentry Hcache Hpaging' Hsatp' Hpmp Hcontrols
      Halign (or_introl Hplan') Hwalk Hbus Hdenied)
      as (body & t_write & Hdata & Hdata_cache & Hframe & Hstore & Hbus' & Hsafe_body & Hvirtual).
    exists body, (ST.E_SAMO_Access_Fault tt), t_write.
    cbn zeta. split; [exact Hdata|]. split; [exact Hdata_cache|]. split; [exact Hframe|].
    split; [constructor|]. split.
    - unfold core_fault_va. rewrite ScalarAccessVirtualRead.add_addr_zero.
      rewrite <- Hdataeq. exact Hstore.
    - split.
      + rewrite <- Hdataeq. replace (mem_write_bytes (sys_ram sys) pa []) with (sys_ram sys)
          by exact Hram. exact Hbus'.
      + split; [rewrite <- Hdataeq; exact Hsafe_body|].
        unfold core_fault_va. rewrite ScalarAccessVirtualRead.add_addr_zero.
        replace (mem_write_bytes (sys_ram sys) pa []) with (sys_ram sys) by exact Hram.
        exact Hvirtual. }
  destruct (@scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap SailFloatOps
    sys h s (input_step_no i) half Fp64 rs src imm 0 [] pa final_tlb walk pa pmp_fault final_tlb
    tlb ic fetch_txns fetched compressed' t_fetch waiting final final_mem trace cause target
    Hdecode16 HC Hdecode Hexecute Hfs Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp Hmask
    Hprovide Hepc Hsd (fun exc' _ => conj (fun _ => Hgva) (Hvec (exception_code exc')))
    Hfixed Hobserved)
    as (trapped & Hcause' & Htarget' & Hlabel & Hwaiting & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  assert (Hmem_board : final_mem = rvc_low_store_memory sys).
  { rewrite Hmem. unfold rvc_low_store_memory. cbn [mem_write_bytes]. reflexivity. }
  assert (Hcache_final : icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
  { rewrite Hic. destruct Hmatch as (Hsource_fetch & Hbus_fetch & _).
    exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
      (sys_ram sys) fetch_txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys)
      ltac:(lia) Hcoherent Hsource_fetch Hbus_fetch)). }
  assert (Hempty : firstn (Z.to_nat 0)
      (word_to_le_bytes (scalar_fp_access_width Fp64) (read_freg h src)) = []) by reflexivity.
  rewrite Hempty, Hram in Hclocked, Hexact, Hlabel.
  rewrite Hdataeq in Hlabel.
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
  exists sys_final, trapped, (mkHartMacroObservation (HTrap false cause target) (fetch_txns ++ walk)).
  split.
  - change (final_mem = mkSailPhysicalMemory (sys_rom sys_final) (sys_ram sys_final)).
    rewrite Hmem_board. unfold rvc_low_store_memory, sys_final,
      scalar_source_board_tick, scalar_source_board. reflexivity.
  - constructor.
    + exact Hlabel.
    + rewrite Hexit. exact Hobserved.
    + exact Hclocked.
    + split.
      * destruct Hclocked as [[Hpath _ _] _].
        eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
      * split; [exact Hcache_final|exact Hexact].
    + exact Hcontrols.
Qed.
