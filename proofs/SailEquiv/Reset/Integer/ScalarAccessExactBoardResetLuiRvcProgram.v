(** Execute an exact reset LUI followed by an arbitrary certified compressed
    ALU program, retaining the actual shared Sail and source endpoint. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions decidable.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailPhysicalBus SailScalarPhysicalBus SailMacro SailIrqUpdate MacroSchedule
  SeqMacroOutcome ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRamOutcomeScheduleAppend
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessExactBoardResetLuiSynchronized
  ScalarAccessExactBoardResetRegisterSuccessorFetch ScalarAccessExactBoardBareRvcRamSchedule
  ScalarAccessExactBoardBareRvcRamProgram BareFetch PCBridge ClockBridge
  TryStepSuccess IrqEquivUpdateFull PrivEquiv_MretSretMacro XRegBridge DecodeEquiv_Upper ExecEquiv_Upper.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition reset_input sys : macro_input :=
  {| input_irqs := derive_irqs board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := 0;
     input_exit_wait := false; input_tick := fun _ => true |}.

Theorem scalar_exact_board_reset_lui_rvc_program_schedule
    `{FloatOps} ram disk sectors (uimm : bv 20) (rd_lui : reg_id) code :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4) in
  let first := tick_clock_state (successful_try_step_state (sail_xwrite entry rd_lui (upper_imm uimm))) in
  ram_word32 ram (hart_pc h) = encode_upper ST.LUI uimm rd_lui ->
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
  intros sys h s sampled entry first Hword Hcode.
  destruct (scalar_exact_board_reset_lui_synchronized_endpoint ram disk sectors uimm rd_lui Hword)
    as (filled & sys1 & h1 & trace & Hhart1 & Hsys1 & Hlabel & _
      & _ & _ & Hsail & Hobs & Hinv1 & Hclock & Hcontrols).
  pose proof (scalar_exact_board_reset_register_successor_fetch_facts filled rd_lui (upper_imm uimm))
    as Hfacts.
  cbv zeta in Hfacts.
  rewrite <- Hhart1 in Hfacts.
  destruct Hfacts as (Hpc1 & Hwait1 & Hpriv1 & _ & Hlegal1 & _).
  assert (Hsource_fields :
    csr_pmp (hart_csr h1) = csr_pmp (hart_csr h) /\
    csr_mie (hart_csr h1) = sail_zero64).
  { rewrite Hhart1. unfold retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd_lui = 0)); split; reflexivity. }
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
