(** * Reset AUIPC establishes the entry to the Machine TOR prelude *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule SailBoardInputs PCBridge
  HartStateEquiv MachineRegisterEquiv XRegBridge SailIrqUpdate IrqEquivTimerProfile
  BareFetch PrivEquiv_MretSret ScalarAccessBoardExactPmaTranslationReflect
  PmpAddressPreservation Sv39EquivPmpScan ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaUpperSchedule
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessEpcWrite
  ScalarAccessExactBoardResetPmpTorSetup ScalarAccessExactBoardResetAuipc
  ScalarAccessExactBoardPmpTorPreludeReady.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_reset_auipc_preserves_pmp cs before after :
  scalar_reset_auipc_preserves_configuration before after ->
  R_pmp cs before ->
  R_pmp cs after.
Proof.
  intros Hframe [Hcfg Haddr].
  constructor; intro j.
  - rewrite (Hcfg j). unfold sail_pmpcfg_at.
    rewrite (Hframe (ST.R_vector_64_bitvector_8 ST.pmpcfg_n))
      by (cbn [scalar_reset_auipc_configuration_registers In]; tauto).
    reflexivity.
  - rewrite (Haddr j). unfold sail_pmpaddr_at.
    rewrite (Hframe (ST.R_vector_64_bitvector_64 ST.pmpaddr_n))
      by (cbn [scalar_reset_auipc_configuration_registers In]; tauto).
    reflexivity.
Qed.

Theorem scalar_exact_board_reset_auipc_tor_ready ram disk sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let i := sail_board_macro_input 0x80000000 sys 0 false in
  ram_word32 ram (hart_pc h) = scalar_reset_auipc_word_for true ->
  exists final trace,
    sail_macro_step (sail_scalar_physical_effects board)
      (input_step_no i) (input_exit_wait i) (input_tick i) s mem false final mem trace /\
    scalar_exact_board_observed_upper_input i s mem /\
    scalar_pmp_slot16_round_safe 0x80000000 i s mem /\
    scalar_tor_machine_ready init_csr_state final /\
    sail_xread final (Z_to_bv 5 5) = scalar_reset_pmp_user_entry /\
    sail_pc final = Z_to_bv 64 0x80000004 /\
    scalar_epc_lookup final false = Z_to_bv 64 0 /\
    scalar_reset_auipc_preserves_configuration s final.
Proof.
  intros board sys h s mem i Hword.
  destruct (scalar_exact_board_reset_auipc_reaches_address ram disk sectors true Hword)
    as (final & trace & Hrun & Hobs & Hx5 & Hpc & Hframe & Hsafe).
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors ltac:(lia))
    as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hready : scalar_tor_machine_ready init_csr_state final).
  { constructor.
    - rewrite Hframe by (unfold scalar_reset_auipc_configuration_registers; simpl; tauto).
      change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
      rewrite (scalar_exact_board_boundary_misa _ _ _ _ Hboundary). reflexivity.
    - rewrite Hframe by (unfold scalar_reset_auipc_configuration_registers; simpl; tauto).
      exact (R_hart_privilege _ _ Hhart).
    - rewrite Hframe by (unfold scalar_reset_auipc_configuration_registers; simpl; tauto).
      exact (R_hart_active h s Hhart eq_refl).
    - rewrite Hframe by (unfold scalar_reset_auipc_configuration_registers; simpl; tauto).
      exact (R_hart_no_trigger_index h s Hhart).
    - rewrite Hframe by (unfold scalar_reset_auipc_configuration_registers; simpl; tauto).
      change (ST.register_lookup (ST.R_bitvector_64 ST.mie) s = sail_zero64).
      rewrite (R_mc_mie _ _ (R_hart_machine_csrs _ _ Hhart)). reflexivity.
    - rewrite Hframe by (unfold scalar_reset_auipc_configuration_registers; simpl; tauto).
      reflexivity.
    - refine (scalar_reset_auipc_preserves_pmp init_csr_state s final Hframe _).
      pose proof (R_hart_pmp _ _ Hhart) as Hpmp.
      change (R_pmp init_csr_state s) in Hpmp.
      exact Hpmp.
    - change (sv39_pmp_addresses_legal (csr_pmp (hart_csr h))).
      unfold h, scalar_board_reset_hart. apply reset_hart_pmp_addresses_legal.
    - rewrite Hframe by (unfold scalar_reset_auipc_configuration_registers; simpl; tauto).
      exact (scalar_exact_board_sv39_pma _ _ (scalar_exact_boundary_controls _ _ _ _ Hboundary)).
    - rewrite Hframe by (unfold scalar_reset_auipc_configuration_registers; simpl; tauto).
      exact (scalar_exact_board_sv39_htif _ _ (scalar_exact_boundary_controls _ _ _ _ Hboundary)). }
  assert (Hepc : scalar_epc_lookup final false = Z_to_bv 64 0).
  { unfold scalar_epc_lookup, scalar_epc_reg.
    change (ST.register_lookup PrivEquiv_MretSret.mepc_reg final = Z_to_bv 64 0).
    rewrite Hframe by (unfold scalar_reset_auipc_configuration_registers; simpl; tauto).
    exact (R_mc_mepc _ _ (R_hart_machine_csrs _ _ Hhart)). }
  exists final, trace.
  exact (conj Hrun (conj Hobs (conj Hsafe (conj Hready (conj Hx5 (conj Hpc (conj Hepc Hframe))))))).
Qed.
