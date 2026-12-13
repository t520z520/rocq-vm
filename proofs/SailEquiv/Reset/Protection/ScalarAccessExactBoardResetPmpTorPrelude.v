(** * Cold-reset execution of the four-instruction Machine TOR prelude *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule SailBoardInputs BareFetch PCBridge
  XRegBridge Sv39EquivPmpScan ScalarAccessEpcWrite ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaUpperSchedule
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessExactBoardResetAuipc
  ScalarAccessExactBoardResetAuipcTorReady ScalarAccessExactBoardResetPmpTorSetup
  ScalarAccessExactBoardResetPmpTorMachineFetch ScalarAccessExactBoardPmpTorPreludePhases
  ScalarAccessExactBoardPmpTorPreludeReady ScalarAccessExactBoardPmpTorPreludePath.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_pmp_tor_prelude ram disk sectors ia ic ie :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let reset := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let iu := sail_board_macro_input 0x80000000 sys 0 false in
  input_tick ia = (fun _ => true) ->
  input_tick ic = (fun _ => true) ->
  input_tick ie = (fun _ => true) ->
  ram_word32 ram (hart_pc scalar_board_reset_hart) = scalar_reset_auipc_word_for true ->
  ram_word32 ram (Z_to_bv 64 0x80000004) = scalar_tor_prelude_word TorPreludeAddress ->
  ram_word32 ram (Z_to_bv 64 0x80000008) = scalar_tor_prelude_word TorPreludeConfig ->
  ram_word32 ram (Z_to_bv 64 0x8000000c) = scalar_tor_prelude_word TorPreludeTarget ->
  exists after_u after_a after_c final tq csf,
    sail_macro_step (sail_scalar_physical_effects board)
      (input_step_no iu) (input_exit_wait iu) (input_tick iu) reset mem false after_u mem tq /\
    scalar_exact_board_observed_upper_input iu reset mem /\
    scalar_pmp_slot16_round_safe 0x80000000 iu reset mem /\
    scalar_tor_exact_prelude_round TorPreludeAddress ia after_u mem after_a /\
    scalar_tor_exact_prelude_round TorPreludeConfig ic after_a mem after_c /\
    scalar_tor_exact_prelude_round TorPreludeTarget ie after_c mem final /\
    scalar_tor_machine_ready csf final /\
    sail_pc final = Z_to_bv 64 0x80000010 /\
    scalar_epc_lookup final false = scalar_reset_pmp_user_entry /\
    scalar_tor_pre_mret_frame reset final /\
    csr_satp csf = csr_satp init_csr_state /\
    satp_mode (csr_satp csf) = 0 /\
    pmp_check (csr_pmp csf) PrivM (Z_to_bv 64 0x80000010) W4 AccFetch = true /\
    pmp_check (csr_pmp csf) PrivU scalar_reset_pmp_user_entry W4 AccFetch = true.
Proof.
  intros board sys reset mem iu Hta Htc Hte Hwu Hwa Hwc Hwe.
  destruct (scalar_exact_board_reset_auipc_tor_ready ram disk sectors Hwu)
    as (after_u & tq & Hu & Hobs & Hsafe & Hready & Hx5 & Hpc & Hepc & Hauipc).
  destruct scalar_reset_pmp_tor_setup
    as (cs1 & cs2 & csf & Hca & Hcc & Hce & Hepc_source & Hmpp & Hsatp & Hlegal & Hupmp).
  destruct (scalar_reset_pmp_tor_machine_fetch cs1 cs2 csf Hca Hcc Hce)
    as (Hpmp2 & Hpmp3 & Hpmp4 & Hsatp_eq).
  destruct (scalar_exact_board_tor_three_csr_steps cs1 cs2 csf ia ic ie
    after_u (sys_rom sys) ram Hta Htc Hte Hready Hpc Hx5 Hepc Hwa Hwc Hwe Hca Hcc Hce Hpmp2 Hpmp3)
    as (after_a & after_c & final & Ha & Hc & He & Hrf & Hpcf & Hepcf & Hframe).
  exists after_u, after_a, after_c, final, tq, csf.
  refine (conj Hu (conj Hobs (conj Hsafe (conj Ha (conj Hc (conj He (conj Hrf
    (conj Hpcf (conj Hepcf (conj _ (conj Hsatp_eq (conj Hsatp (conj Hpmp4 Hupmp))))))))))))).
  intros r Hr. rewrite Hframe by exact Hr. apply Hauipc.
  unfold scalar_tor_pre_mret_controls in Hr. simpl in Hr.
  unfold scalar_reset_auipc_configuration_registers. simpl.
  destruct Hr as [<-|[<-|[<-|[<-|[<-|[]]]]]]; tauto.
Qed.
