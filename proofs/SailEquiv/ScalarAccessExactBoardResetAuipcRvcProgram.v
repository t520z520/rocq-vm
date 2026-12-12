(** Cold-reset AUIPC followed by a certified compressed ALU RAM program. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions decidable.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailPhysicalBus SailScalarPhysicalBus SailMacro SailIrqUpdate MacroSchedule
  SeqMacroOutcome ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRamOutcomeScheduleAppend
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessExactBoardResetAuipcEndpointFocused
  ScalarAccessExactBoardResetRegisterSuccessorFetch ScalarAccessExactBoardBareRvcRamSchedule
  ScalarAccessExactBoardBareRvcRamProgram BareFetch PCBridge ClockBridge
  Sv39EquivPmpScan TryStepSuccess IrqEquivUpdateFull PrivEquiv_MretSretMacro XRegBridge DecodeEquiv_Upper
  ExecEquiv_Upper.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition reset_input sys : macro_input :=
  {| input_irqs := derive_irqs board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := 0;
     input_exit_wait := false; input_tick := fun _ => true |}.

Theorem scalar_exact_board_reset_auipc_rvc_program_schedule
    `{FloatOps} ram disk sectors (uimm : bv 20) (rd_auipc : reg_id) code :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4) in
  let value := bv_add (sail_pc entry) (upper_imm uimm) in
  let first := tick_clock_state (successful_try_step_state
    (sail_xwrite entry rd_auipc value)) in
  ram_word32 ram (hart_pc h) = encode_upper ST.AUIPC uimm rd_auipc ->
  scalar_bare_rvc_ram_program ram (csr_pmp (hart_csr h)) (Z_to_bv 64 0x80000004) code ->
  exists sys1 trace inputs boundaries observations sysf hf sf,
    scalar_exact_board_ram_outcome_schedule ram disk sectors sys h s
      (reset_input sys :: inputs) ((false, first, memory sys1, trace) :: boundaries)
      (mkHartMacroObservation HRetired (fetch32_txns ram (hart_pc h)) :: observations) sysf hf /\
    length observations = length code /\
    scalar_ram_outcome_last_state first boundaries = sf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    memory sysf = memory sys.
Proof.
  intros sys h s sampled entry value first Hword Hcode.
  destruct (scalar_exact_board_reset_auipc_endpoint_focused
      ram disk sectors uimm rd_auipc Hword)
    as (filled & sys1 & h1 & trace & Hhart1 & Hsys1 & Hlabel & _
      & _ & _ & Hsail & Hobs & Hinv1 & Hclock & Hcontrols).
  assert (Hfacts :
    hart_pc h1 = Z_to_bv 64 0x80000004 /\
    hart_wait h1 = false /\
    hart_priv h1 = PrivM /\
    translation_active (hart_csr h1) (hart_priv h1) = false /\
    sv39_pmp_addresses_legal (csr_pmp (hart_csr h1))).
  { rewrite Hhart1.
    destruct (scalar_exact_board_reset_register_successor_fetch_facts filled rd_auipc
      (bv_add (hart_pc h) (upper_imm uimm)))
      as (Hpc & Hwait & Hpriv & Hbare & Hlegal & _).
    exact (conj Hpc (conj Hwait (conj Hpriv (conj Hbare Hlegal)))). }
  destruct Hfacts as (Hpc1 & Hwait1 & Hpriv1 & _ & Hlegal1).
  assert (Hsource_fields :
    csr_pmp (hart_csr h1) = csr_pmp (hart_csr h) /\
    csr_mie (hart_csr h1) = sail_zero64).
  { rewrite Hhart1. unfold retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd_auipc = 0)); split; reflexivity. }
  destruct Hsource_fields as (Hpmp1 & Hmie1).
  assert (Hprogram1 :
    scalar_bare_rvc_ram_program ram (csr_pmp (hart_csr h1)) (hart_pc h1) code).
  { rewrite Hpmp1, Hpc1. exact Hcode. }
  destruct (scalar_bare_rvc_ram_program_path ram code h1 Hwait1 Hpriv1 Hmie1 Hlegal1 Hprogram1)
    as (observations & hf & Hpath & Hlength).
  assert (Hram1 : sys_ram sys1 = ram) by (rewrite Hsys1; reflexivity).
  assert (Hmem1 : memory sys1 = memory sys) by (rewrite Hsys1; reflexivity).
  destruct (scalar_exact_board_bare_rvc_ram_schedule ram disk sectors ram h1 observations hf
      Hpath sys1 first 1 Hram1 Hinv1)
    as (inputs & boundaries & sysf & sf & Hsuffix & _ & Hlast & Hinvf & Hmemf).
  exists sys1, trace, inputs, boundaries, observations, sysf, hf, sf.
  split; [|exact (conj Hlength (conj Hlast (conj Hinvf (eq_trans Hmemf Hmem1))))].
  eapply ScalarRamOutcomeScheduleNext.
  - change (sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s (memory sys) false first (memory sys1) trace).
    rewrite Hmem1. exact Hsail.
  - constructor; [exact Hlabel|exact Hobs|exact Hclock|exact Hinv1|exact Hcontrols].
  - exact Hsuffix.
Qed.
