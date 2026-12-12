(** * Observed compressed FP-load bare misaligned physical-fault matcher *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpEnabledDecode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunBindInversion SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  ClockBridge HartStateEquiv MachineRegisterEquiv IrqEquivUpdateFull JumpAlignment ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaObservedCompressedTrapFetchFocused
  ScalarAccessBoardExactPmaObservedRvcFpLoadVirtualFault
  ScalarAccessBoardExactPmaBareLoadDenial ScalarAccessPaging ScalarPagingProfilePreservation PmpEquiv
  ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchMatch
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ICacheBoundary ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.

Local Definition rvc_load_trap_board := sail_rva20s64_board_config 0x80000000.
Local Definition rvc_load_trap_cfg := board_to_platform_cfg rvc_load_trap_board 0.
Local Definition rvc_load_trap_handle := sail_scalar_physical_effects rvc_load_trap_board.
Local Definition rvc_load_trap_bus :=
  ram_bus_step (vb_ram_base rvc_load_trap_board) (vb_ram_size rvc_load_trap_board).
Local Definition rvc_load_trap_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Lemma rvc_load_trap_use_fixed_clock i s b waiting final final_mem trace :
  input_exit_wait i = false ->
  macro_ticks_once i ->
  sail_macro_step rvc_load_trap_handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s b waiting final final_mem trace ->
  sail_macro_step rvc_load_trap_handle (input_step_no i) false (fun _ => true)
    s b waiting final final_mem trace.
Proof.
  intros Hexit Htick Hrun. rewrite Hexit in Hrun.
  unfold sail_macro_step, sail_macro_program in *.
  apply sail_run_bind_decompose in Hrun.
  destruct Hrun as (result & middle & before & after & Hmain & Hclock & ->).
  eapply sail_run_bind; [exact Hmain|]. now rewrite Htick in Hclock.
Qed.

(** The callback identifies the decoded source load and bare protection denial
    for the concrete served fetch. *)
Definition scalar_exact_board_observed_rvc_fp_bare_misaligned_load_physical_trap_input
    i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  forall waiting final final_mem trace,
    sail_macro_step rvc_load_trap_handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc cause target,
      sail_macro_observes_hart_outcome rvc_load_trap_handle (input_step_no i)
        (input_exit_wait i) s mem waiting trace (HTrap false cause target) /\
      sail_macro_observation rvc_load_trap_handle (input_step_no i) (input_exit_wait i)
        initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = true /\
      forall half, ST.instr_info_instbits info = bv_zero_extend 32 half ->
      forall sys h tlb ic txns fetched t_fetch,
        R_scalar_exact_board_boundary 0x80000000 sys h s ->
        mem = rvc_load_trap_memory sys ->
          scalar_exact_board_fetch_match_witness h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) txns
          (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        exists rs rd (imm : bv 12) pmp_fault,
          decode16 half = Some (I_FLoad Fp64 rd rs (sext64 imm)) /\
          let w := scalar_fp_access_width Fp64 in
          let va := bv_add (read_xreg h rs) (sext64 imm) in
          let cs := hart_csr h in
          let priv := hart_priv h in
          let eff := effective_priv cs priv AccLoad in
          is_aligned va w = false /\
          translation_active cs eff = false /\
          match pmp_fault with
          | Some fault =>
              sail_physical_byte_range (vb_ram_base rvc_load_trap_board)
                (vb_ram_size rvc_load_trap_board) va (width_bytes w) = true /\
              scalar_first_denied
                (scalar_physical_checks cs eff AccLoad va (width_bytes w) pma_ram_attrs) = Some fault
          | None => pma_check_range rvc_load_trap_cfg va (width_bytes_Z w) AccLoad false false = None
          end.


Theorem scalar_exact_board_observed_rvc_fp_bare_misaligned_load_physical_trap_matcher
    initial_ram disk sectors :
  @scalar_exact_board_ram_outcome_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_rvc_fp_bare_misaligned_load_physical_trap_input.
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
  pose proof (rvc_load_trap_use_fixed_clock
    i s (rvc_load_trap_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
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
    as (rs & rd & imm & pmp_fault & Hdecode16 & Halign & Hbare & Hdenied).
  destruct (scalar_exact_board_fetched_rvc_fp_load_decode sys h s _ _ tlb fetched t_fetch
    half rd rs imm Hboundary Hmatch Hfs Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (fault_va := match pmp_fault with Some fault => fault | None => va end).
  destruct (@scalar_exact_board_observed_rvc_fp_load_from_virtual_fault SailFloatOps
    sys h s (input_step_no i) half Fp64 rs rd imm compressed ExcLoadAccessFault fault_va
    (fun _ => True) tlb ic txns fetched t_fetch waiting final final_mem trace cause target
    Hdecode16 HC Hdecode Hexecute Hfs Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp
    (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccLoad) (fun _ => HpmmM))
    ltac:(intros entry postfetch ai Hentry Hcache Hcontrols;
      pose proof (scalar_paging_registers_from_hart postfetch entry
        (effective_priv (hart_csr h) (hart_priv h) AccLoad) Hentry Hpaging Hsatp) as Hregisters;
      destruct pmp_fault as [fault|];
      [ destruct Hdenied as [Hrange Hdeny];
        destruct (scalar_exact_board_bare_single_fragment_load_pmp_denied 0x80000000
          (hart_csr h) (hart_priv h) tlb entry (sys_rom sys) (sys_ram sys) va fault
          (scalar_fp_access_width Fp64) ltac:(lia) Halign Hregisters Hbare
          (scalar_exact_board_sv39_pma _ _ Hcontrols)
          (scalar_exact_board_sv39_htif _ _ Hcontrols) (R_hart_pmp _ _ Hentry) Hpmp Hrange Hdeny)
          as (reads & prefix & t_read & Hload & Hbus & Hsafe_data & _ & _ & Hvirtual)
      | destruct (scalar_exact_board_bare_single_fragment_load_pma_denied 0x80000000
          (hart_csr h) (hart_priv h) tlb entry (sys_rom sys) (sys_ram sys) va
          (scalar_fp_access_width Fp64) ltac:(lia) Halign Hregisters Hbare
          (scalar_exact_board_sv39_pma _ _ Hcontrols) (R_hart_pmp _ _ Hentry) Hpmp Hdenied)
          as (t_read & Hload & Hvirtual);
        set (reads := @nil BusTxn);
        assert (Hbus : bus_txns_step rvc_load_trap_bus reads (sys_ram sys) (sys_ram sys)) by (exact (@BusTxns_Nil _ rvc_load_trap_bus (sys_ram sys)));
        assert (Hsafe_data : Forall scalar_ram_load_store_success reads) by (exact (Forall_nil scalar_ram_load_store_success)) ];
      (exists entry, tlb, (ST.E_Load_Access_Fault tt), reads, t_read;
      cbn zeta;
      split; [exact I|]; split; [constructor|]; split; [exact Hload|];
      split; [exact Hbus|]; split; [exact Hsafe_data|]; split;
      [change (R_hart (set_tlb (set_icache (set_tlb h tlb) ic) tlb) entry);
       replace (set_tlb (set_icache (set_tlb h tlb) ic) tlb) with (set_icache (set_tlb h tlb) ic) by (destruct h; reflexivity); exact Hentry
      |split; [exact Hcache|]; split; [intros; reflexivity|exact Hvirtual]]))
    Hepc Hsd (fun exc' _ => conj (fun _ => Hgva) (Hvec (exception_code exc'))) Hfixed Hobserved)
    as (trapped & reads & _ & _ & _ & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  exists (scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))), trapped,
    (mkHartMacroObservation (HTrap false cause target) (txns ++ reads)).
  split; [exact Hmem|]. constructor.
  - exact Hlabel.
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
