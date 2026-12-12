(** * Replay observed first-fragment misaligned floating-point store physical access traps *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull FenceEquiv MacroSchedule ICacheBoundary SeqMacroOutcome
  BoundaryOutcomeAgreement ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

From Stdlib Require Import Lia.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls SailRunDeterminism
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBaseAluSchedule
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaFetchCoherence SailMacroOutcome.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedFpAlignedLoad
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding ScalarPagingProfilePreservation
  SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetch ICacheBoundary.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveFetchInstructionBits
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardExactPmaObservedFpSplitStoreHighTranslationTrap
  ScalarAccessBoardExactPmaFpMisalignedStoreFirstPhysicalFault
  ScalarAccessSourceGeometry ScalarAccessGeometry.

Import ListNotations.
From RocqVMProofs.SailEquiv Require Import PmpEquiv ScalarAccessBoardExactPmaTranslation.
From RocqVM.ISA Require Import PMP.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_observed_fp_misaligned_store_first_physical_trap_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc raw fmt cause target,
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause target) /\
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = raw /\
      bv_extract 0 7 raw = Z_to_bv 7 0x27 /\
      bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
      forall sys h tlb ic txns fetched t_fetch,
        R_scalar_exact_board_boundary 0x80000000 sys h s ->
        mem = board_memory sys ->
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) txns (FetchOk 4 raw (decode32 raw) tlb ic)
          (ST.F_Base raw) tlb fetched t_fetch ->
        let va := bv_add (read_xreg h (bv_extract 15 5 raw)) (sext64 (bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw))) in
        let w := scalar_fp_access_width fmt in
        is_aligned va w = false /\
        let paged := translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccStore) in
        let first := scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w) in
        ((paged = true /\ first < width_bytes_Z w) \/
          scalar_virtual_ranges paged va w = [(va, width_bytes w)]) /\
        exists walk pa pmp_fault final_tlb,
          let cs := hart_csr h in
          let priv := hart_priv h in
          let eff := effective_priv cs priv AccStore in
          translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) /\
          bus_txns_step bus walk (sys_ram sys) (sys_ram sys) /\
          match pmp_fault with
          | Some fault =>
              sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat (if paged then first else width_bytes_Z w)) = true /\
              scalar_first_denied
                (scalar_physical_checks cs eff AccStore pa (Z.to_nat (if paged then first else width_bytes_Z w)) pma_ram_attrs) = Some fault
          | None => pma_check_range cfg pa (if paged then first else width_bytes_Z w) AccStore false false = None
          end.

Theorem scalar_exact_board_observed_fp_misaligned_store_first_physical_trap_matcher
    initial_ram disk sectors :
  @scalar_exact_board_ram_outcome_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_fp_misaligned_store_first_physical_trap_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant HpmmM (Hexit & Htick & Hfs & Hadmit) Hrun.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  destruct (Hadmit waiting final final_mem trace Hrun)
    as (info & fault_priv & context & fault_pc & raw & fmt & cause & target
      & Hobserved & Htyped & Hcompressed & Hbits & Hopcode & Hwidth & Hroute).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite Hexit in Htyped, Hobserved.
  destruct (scalar_exact_board_reachable_observed_base_trap_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace cause target
    fault_priv context fault_pc info raw Hinvariant Hfixed Hobserved Htyped Hcompressed Hbits)
    as (Hwait & txns & tlb & ic & fetched & t_fetch & Hmatch & Hsafe).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace cause target Hboundary Hwait Hfixed Hobserved) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & _ & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct (Hroute sys h tlb ic txns fetched t_fetch Hboundary eq_refl Hmatch)
    as (Hmisalign & Hgeometry & walk & pa & pmp_fault & final_tlb & Htranslation & Hserved & Hdenied).
  set (va := bv_add (read_xreg h (bv_extract 15 5 raw)) (sext64 (bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)))) in *.
  set (w := scalar_fp_access_width fmt) in *.
  set (width := width_bytes_Z w) in *.
  set (paged := translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccStore)) in *.
  set (first := scalar_first_page_bytes (bv_unsigned va) width) in *.
  set (len := if paged then first else width) in *.
  assert (Hwidth_positive : 1 <= width <= 8).
  { destruct fmt; cbv [width w scalar_fp_access_width width_bytes_Z width_bytes]; lia. }
  pose proof (sail_scalar_page_split va width Hwidth_positive) as Hsplit.
  fold first in Hsplit.
  assert (Hplan : (paged = true /\ 0 < len < width /\
    @Sail.split_on_page_boundary 64 va width = ST.returnM (len, width - len)) \/
    (len = width /\ scalar_virtual_ranges paged va w = [(va, width_bytes w)])).
  { destruct Hgeometry as [[Hpaged Hcross]|Hsingle].
    - left. unfold len. rewrite Hpaged. split; [reflexivity|]. split; [|exact Hsplit]. split; [|exact Hcross].
      unfold first, scalar_first_page_bytes. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia.
    - right. split; [|exact Hsingle]. unfold len. destruct paged; [|reflexivity].
      destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hparts & Hranges).
      fold width in Hparts. rewrite Hsplit in Hparts. injection Hparts as <- <-.
      rewrite Hsingle in Hranges. change (true && (0 <? width - first))%bool with (0 <? width - first) in Hranges.
      destruct (0 <? width - first) eqn:Hrest; [discriminate Hranges|].
      apply Z.ltb_ge in Hrest. apply Z.le_antisymm; [unfold first, scalar_first_page_bytes; apply Z.le_min_l|lia]. }
  set (fault_va := match pmp_fault with
    | Some fault => scalar_fault_address va pa fault
    | None => va
    end).
  destruct (@scalar_exact_board_observed_fp_split_store_high_fault SailFloatOps sys h s
    (input_step_no i) raw fmt 0 [] pa final_tlb walk ExcStoreAccessFault fault_va
    tlb ic txns fetched t_fetch waiting final final_mem trace cause target
    Hopcode Hwidth Hfs Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp
    (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccStore) (fun _ => HpmmM))
    ltac:(intros entry postfetch Hentry Hcache Hcontrols;
      destruct (scalar_exact_board_fp_misaligned_store_first_physical_fault_from_walks
        postfetch final_tlb entry (sys_rom sys) (sys_ram sys) va pa pmp_fault
        fmt len (read_freg h (bv_extract 20 5 raw)) walk
        Hentry Hcache Hpaging Hsatp Hpmp Hcontrols Hmisalign Hplan Htranslation Hserved Hdenied)
        as (body & t_write & Hdata & Hdata_cache & Hframe & Hstore & Hbus & Hsafe_data & Hvirtual);
      exists body, (ST.E_SAMO_Access_Fault tt), t_write;
      cbn zeta;
      split; [exact Hdata|]; split; [exact Hdata_cache|]; split; [exact Hframe|];
      split; [constructor|];
      exact (conj Hstore (conj Hbus (conj Hsafe_data Hvirtual))))
    Hepc Hsd (fun exc' _ => conj (fun _ => Hgva) (Hvec (exception_code exc'))) Hfixed Hobserved)
    as (trapped & _ & _ & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  exists (scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))), trapped,
      (mkHartMacroObservation (HTrap false cause target) (txns ++ walk)).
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
          (sys_ram sys) txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hsource Hbus)).
    + exact Hcontrols.
Qed.
