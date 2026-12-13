(** * Complete aligned AMO data dispatch from sampled fetch *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus ClockBridge HartStateEquiv IrqEquivUpdateFull
  MacroSchedule ICacheBoundary ScalarAccessPointerMask ScalarAccessAmoEncoding ScalarAccessBoardClockSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaAmo ScalarAccessBoardExactPmaAmoTranslationFault
  ScalarAccessBoardExactPmaAmoProtectionTrap ScalarAccessBoardExactPmaAtomicSourceCases.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_amo_aligned_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists aw op aq rl rd rs1 rs2 fetched trace,
    let raw := scalar_amo_word aw op aq rl rs1 rs2 rd in
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    forall sys h txns tlb ic,
      related sys h s -> mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccAMO in
      let va := read_xreg h rs1 in
      let w := atomic_width_to_access aw in
      (eff = PrivM -> scalar_pmm_disabled s PrivM) /\
      is_aligned va w = true /\
      forall walk pa tlb_data,
        translate_addr_direct cfg cs tlb priv AccAMO va walk (TransOk pa tlb_data) ->
        bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
          walk (sys_ram sys) (sys_ram sys) ->
        pmp_check (csr_pmp cs) eff pa w AccAMO = true ->
        pma_check_access cfg pa w AccAMO false false = Some pma_ram_attrs ->
        forall addr b, ic !! addr = Some b ->
          bv_unsigned addr < bv_unsigned pa \/
          bv_unsigned pa + width_bytes_Z w <= bv_unsigned addr).

Theorem scalar_exact_board_amo_aligned_round i sys h s :
  related sys h s ->
  scalar_exact_board_amo_aligned_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (_ & _ & Hactive & Hdispatch & aw & op & aq & rl & rd & rs1 & rs2 & fetched & tf & Hactual & Hpolicy).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  assert (Hwait : hart_wait h = false)
    by exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Hpc & Hepc & Hsd & Hnonguest & Hvec & Hpmm).
  set (raw := scalar_amo_word aw op aq rl rs1 rs2 rd) in *.
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched tf
    Hboundary Hpaging Hsatp Hlegal Hcoherent Hpc Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & Hicache).
  pose proof (proj1 Hmatch) as Hsource.
  destruct (Hpolicy sys h txns tlb ic Hrelated eq_refl Hsource)
    as (Hmachine & Halign & Hcache).
  assert (Hkind : ((AccAMO = AccLoad /\ false = true) \/
    (AccAMO = AccStore /\ false = true) \/ (AccAMO = AccAMO /\ false = false))).
  { right. right. split; reflexivity. }
  destruct (scalar_exact_board_aligned_atomic_source_cases 0x80000000 0 (hart_csr h) tlb
    (hart_priv h) AccAMO false (read_xreg h rs1) aw (sys_ram sys) ltac:(lia)
    Hkind Halign) as (walk & [pa tlb_data|fault] & Htranslate & Hwalk & _ & Hcase).
  - destruct Hcase as (_ & [Hdeny | (Hallow & Hrange & Hpma)]).
    + set (h_read := set_icache (set_tlb h tlb_data) ic).
      set (code := exception_code ExcStoreAccessFault).
      set (htrap := apply_trap h_read false code (read_xreg h rs1)).
      set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
      destruct (scalar_exact_board_aligned_amo_protection_trap_from_fetch sys h s (input_step_no i)
        aw op aq rl rs1 rs2 rd tlb ic pa tlb_data txns walk fetched tf
        Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
        (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccAMO) Hmachine)
        Halign Htranslate Hwalk Hdeny Hepc Hsd (fun _ => Hnonguest) (Hvec code))
        as (final & trace & _ & Hsail & _ & [[Hschedule _ _] _] & Hfinal).
      exists sys_final, htrap, final, trace. split; [exact Hschedule|]. split; [exact Hsail|].
      split.
      * eapply rt_trans; [exact Hreach|].
        now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
      * split; [|exact Hfinal].
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
        unfold htrap, apply_trap, take_trap. cbn beta zeta.
        destruct (_ && _); exact Hicache.
    + exact (scalar_exact_board_amo_success_from_matched_policy initial_ram disk sectors
        i sys h s aw op aq rl rd rs1 rs2 txns tlb ic fetched tf walk pa tlb_data
        Hrelated Hwait Hnone Hmatch Htrace Hicache Hmachine Halign Htranslate Hwalk Hallow Hrange
        (Hcache walk pa tlb_data Htranslate Hwalk Hallow Hpma)).
  - exact (scalar_exact_board_amo_translation_fault_from_matched_policy initial_ram disk sectors
      i sys h s aw op aq rl rd rs1 rs2 txns tlb ic fetched tf walk fault
      Hrelated Hwait Hnone Hmatch Htrace Hicache Halign Htranslate Hwalk).
Qed.

End Replay.
