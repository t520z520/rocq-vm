(** * Replay actual compressed W4 timer writes in the exact board outcome relation *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailRunDeterminism BoundaryOutcomeAgreement SailPhysicalBus SailScalarPhysicalBus HartStateEquiv
  MachineRegisterEquiv JumpAlignment ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredFetchWitness
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardClockSchedule BoardMmioTrace
  ScalarAccessBoardControls ScalarAccessPointerMask MacroSchedule SeqMacroOutcome
  ScalarAccessRvcOrdinaryStoreDecode ScalarAccessRvcOrdinaryStoreDecodeInverse
  ScalarAccessBoardExactPmaTimerLoad
  ScalarAccessBoardExactPmaCompressedTimerWordStoreRound
  ScalarAccessBoardExactPmaClintWordStore ScalarAccessBoardClintWordStoreRoute
  ClintEquiv_TimerW4Store ScalarAccessExecuteStore.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Definition boundary `{FloatOps} initial_ram disk sectors sys h s :=
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s /\
  scalar_pmm_disabled s PrivM.

Local Lemma scalar_timer_store_controls_preserve_pmm s final :
  scalar_board_controls_preserved s final ->
  scalar_pmm_disabled s PrivM -> scalar_pmm_disabled final PrivM.
Proof.
  intros Hcontrols Hpmm. unfold scalar_pmm_disabled in *.
  rewrite (Hcontrols (ST.R_bitvector_64 ST.mseccfg)
    ltac:(unfold scalar_board_control_registers; simpl; tauto)).
  exact Hpmm.
Qed.

Definition scalar_exact_board_compressed_w4_timer_store_route compare high h (half : word16) : Prop :=
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let addr := sail_clint_timer_word_store_pa compare high in
  (exists rs1 rs2 imm, decode16 half = Some (I_Store W4 rs1 rs2 imm) /\
    bv_add (read_xreg h rs1) imm = addr) /\
  eff = PrivM /\
  pmp_check (csr_pmp cs) eff addr W4 AccStore = true.

Definition scalar_exact_board_observed_compressed_w4_timer_store_input `{FloatOps}
    initial_ram disk sectors i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists compare high,
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace HRetired /\
      forall info,
        sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
          (observe_sail_macro_outcome initial (input_exit_wait i) waiting
            (ST.Step_Execute (ST.Retire_Success tt, info))) ->
        ST.instr_info_compressed info = true /\
        forall half,
          ST.instr_info_instbits info = bv_zero_extend 32 half ->
          scalar_exact_board_compressed_w4_timer_store_route compare high h half.

Theorem scalar_exact_board_observed_compressed_w4_timer_store_round `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  boundary initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_compressed_w4_timer_store_input initial_ram disk sectors
    i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists compare high fetch_txns data sys_final retired,
    let sys_written := scalar_source_write_clint_timer_word compare high sys data in
    let txn := scalar_source_clint_timer_word_store_txn compare high data in
    final_mem = board_memory sys_final /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0))
      h sys (mkHartMacroObservation HRetired (fetch_txns ++ [txn])) retired sys_written /\
    board_mmio_trace board (fetch_txns ++ [txn]) = [txn] /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys_final retired final /\
    boundary initial_ram disk sectors sys_final retired final.
Proof.
  intros Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (compare & high & Hobserve & Hroute).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock i s (board_memory sys)
    waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  pose proof Hobserve as Hobserve_fixed.
  rewrite Hexit in Hobserve_fixed, Hroute.
  pose proof Hboundary as ((Hreach & Hcoherent & Hrelated) & Hpmm).
  destruct (scalar_exact_board_reachable_observed_retirement_fetch_bits
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    (conj Hreach (conj Hcoherent Hrelated)) Hfixed Hobserve_fixed)
    as (Hwait & info & fetch_txns & tlb & ic & fetched & t_fetch & Htyped & _ & Horigin).
  destruct (Hroute info Htyped) as (Hcompressed & Hpolicy).
  destruct Horigin as [(raw & Hbase & _ & _) | (half & _ & Hbits & Hmatch)];
    [congruence|].
  destruct (Hpolicy half Hbits) as ((base & data & offset & Hdecode & Haddr) & Hmachine & Hallow).
  pose proof (rvc_ordinary_store_bits_from_source_decode half W4 base data offset Hdecode) as Hform.
  pose proof Hmatch as (_ & _ & _ & _ & Hfetched & _).
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hrelated) as Hmisa.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hrelated) as Hhart.
  assert (HC : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg fetched) =
      Z_to_bv 1 1).
    change (ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa) in Hmisa.
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hfetched)).
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hhart)) in Hmisa.
    change (Sail._get_Misa_C (csr_misa (hart_csr h)) = Z_to_bv 1 1).
    rewrite Hmisa. apply bv_eq. reflexivity. }
  destruct (rvc_ordinary_store_decode_execute_agrees reject_effects fetched half Hform HC)
    as (Hexpected & _ & _).
  set (encoding := rvc_ordinary_store_encoding half).
  assert (Hinstr : I_Store (rvc_store_width encoding) (rvc_store_base encoding)
      (rvc_store_data_register encoding) (sext64 (rvc_store_offset encoding)) =
      I_Store W4 base data offset).
  { cbv beta zeta in Hexpected. rewrite Hdecode in Hexpected.
    exact (eq_sym (f_equal (fun decoded => match decoded with
      | Some instruction => instruction | None => I_Store W4 base data offset
      end) Hexpected)). }
  assert (Hwidth : rvc_store_width encoding = W4).
  { exact (f_equal (fun decoded => match decoded with
      | I_Store width _ _ _ => width | _ => W1
      end) Hinstr). }
  assert (Haddr' : bv_add (read_xreg h (rvc_store_base encoding))
      (sext64 (rvc_store_offset encoding)) = sail_clint_timer_word_store_pa compare high).
  { exact (eq_trans (f_equal (fun decoded => match decoded with
      | I_Store _ rs1 _ imm => bv_add (read_xreg h rs1) imm
      | _ => sail_clint_timer_word_store_pa compare high
      end) Hinstr) Haddr). }
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace Hrelated Hwait Hfixed Hobserve_fixed) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hrelated) as (Hpaging & Hsatp & Hstatus & Hlegal & _).
  assert (Heff : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccStore))
    by now rewrite Hmachine.
  destruct (scalar_exact_board_compressed_w4_timer_store_from_matched_fetch sys h s
    (input_step_no i) half tlb ic fetch_txns fetched t_fetch compare high Hrelated Hwait Hnone Hform Hwidth
    Hmatch Hcoherent Haddr' Hmachine Hstatus Hpaging Hsatp Heff Hlegal Hallow)
    as (expected & expected_trace & Hprojection & Hsource & Hrun_expected & _ & Hclock & Hnext & Hcache & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hrun_expected)
    as (_ & Hend & Hmemory & _).
  subst expected.
  set (retired := retire_to (set_sbuf (set_icache (set_tlb h tlb) ic) [])
    (bv_add_Z (hart_pc h) 2)).
  set (data_word := scalar_store_payload W4 (read_xreg h (rvc_store_data_register encoding))).
  set (sys_written := scalar_source_write_clint_timer_word compare high sys data_word).
  set (sys_final := scalar_source_board_tick (scalar_source_board retired sys_written (sys_ram sys))).
  exists compare, high, fetch_txns, data_word, sys_final, retired.
  split; [exact Hmemory|].
  split; [exact Hsource|]. split; [exact Hprojection|].
  split; [exact Hobserve|]. split; [exact Hclock|].
  split; [|exact (scalar_timer_store_controls_preserve_pmm s final Hcontrols Hpmm)].
  split.
  - destruct Hclock as [[Hschedule _ _] _].
    eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  - exact (conj Hcache Hnext).
Qed.
