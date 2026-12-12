(** Two typed retirements from the same exact reset boundary. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailPhysicalBus SailScalarPhysicalBus SailMacro MacroSchedule
  SeqMacroOutcome ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessSourceBoardMacro ScalarAccessExactBoardResetLuiSynchronized
  ScalarAccessExactBoardResetRegisterSuccessorFetch ScalarAccessExactBoardBareColdAlignedRvcMatchedRound
  ScalarAccessSourceRamTrace BareFetch RamChunks RvcDecode RvcAddiComposition DecodedBaseALU RvcEquiv_AluMacro ScalarAccessBoardDispatchRvcWrite PCBridge ClockBridge
  TryStepSuccess IrqEquivUpdateFull PrivEquiv_MretSretMacro XRegBridge
  DecodeEquiv_Upper ExecEquiv_Upper.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition one_tick_input sys (n : Z) : macro_input :=
  {| input_irqs := derive_irqs board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := n;
     input_exit_wait := false; input_tick := fun _ => true |}.

Theorem scalar_exact_board_reset_lui_c_addi_schedule
    `{FloatOps} ram disk sectors (uimm : bv 20) (rd_lui : reg_id)
    (half : word16) (imm : bv 6) (rd_addi : reg_id) :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4) in
  let first := tick_clock_state (successful_try_step_state (sail_xwrite entry rd_lui (upper_imm uimm))) in
  let next_pc := Z_to_bv 64 0x80000004 in
  let body := RvcBaseALU (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd_addi) in
  ram_word32 ram (hart_pc h) = encode_upper ST.LUI uimm rd_lui ->
  ram_half ram next_pc = half ->
  rvc_ci_fields half imm rd_addi ->
  ST.Regidx rd_addi <> ST.Regidx rvc_x0 ->
  exists filled sys1 h1 trace1 sys2 h2 final trace2,
    h1 = retire_to (write_xreg (set_icache (set_tlb h (hart_tlb h)) filled)
      rd_lui (upper_imm uimm)) (bv_add_Z (hart_pc h) 4) /\
    h2 = set_sbuf (retire_rvc_body h1 body rd_addi (hart_tlb h1)
      (icache_insert_half (hart_icache h1) (hart_pc h1)
        (ram_half (sys_ram sys1) (hart_pc h1)))) [] /\
    scalar_exact_board_ram_outcome_schedule ram disk sectors sys h s
      [one_tick_input sys 0; one_tick_input sys1 1]
      [(false, first, memory sys1, trace1); (false, final, memory sys2, trace2)]
      [mkHartMacroObservation HRetired (fetch32_txns ram (hart_pc h));
       mkHartMacroObservation HRetired [ram_read_txn ram RFetch (next_pc, W2)]] sys2 h2 /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sys2 h2 final /\
    memory sys2 = memory sys.
Proof.
  intros sys h s sampled entry first next_pc body Hword Hhalf Hfields Hnonzero.
  destruct (scalar_exact_board_reset_lui_synchronized_endpoint ram disk sectors uimm rd_lui Hword)
    as (filled & sys1 & h1 & trace1 & Hhart1 & Hsys1 & Hlabel1 & _
      & _ & _ & Hsail1 & Hobs1 & Hinv1 & Hclock1 & Hcontrols1).
  pose proof (scalar_exact_board_reset_register_successor_fetch_facts filled rd_lui (upper_imm uimm))
    as Hfacts.
  cbv zeta in Hfacts.
  rewrite <- Hhart1 in Hfacts.
  destruct Hfacts as (Hpc1 & Hwait1 & Hpriv1 & Hbare1 & Hlegal1 & Halign1 & Hrange1 & Hpmp1 & Hirq1).
  assert (Hram1 : sys_ram sys1 = ram) by (rewrite Hsys1; reflexivity).
  assert (Hmem1 : memory sys1 = memory sys) by (rewrite Hsys1; reflexivity).
  assert (Hhalf1 : ram_half (sys_ram sys1) (hart_pc h1) = half).
  { rewrite Hram1, Hpc1. exact Hhalf. }
  pose proof (scalar_rvc_c_addi_encoding half imm rd_addi Hfields Hnonzero) as Hencoding.
  rewrite <- Hhalf1 in Hencoding.
  set (ic := icache_insert_half (hart_icache h1) (hart_pc h1)
    (ram_half (sys_ram sys1) (hart_pc h1))).
  set (h2 := set_sbuf (retire_rvc_body h1 body rd_addi (hart_tlb h1) ic) []).
  set (sys2 := scalar_source_board_tick (scalar_source_board h2 sys1 (sys_ram sys1))).
  destruct (scalar_exact_board_rvc_matched_round_from_bare_fetch ram disk sectors sys1 h1 first 1
    (ST.C_ADDI (imm, ST.Regidx rd_addi)) body rd_addi Hinv1 Hwait1
    (Hirq1 _ _) Hpriv1 Hencoding Hbare1 Hlegal1 Halign1 Hrange1 Hpmp1)
    as (final & trace2 & Hlabel2 & Hsail2 & Hobs2 & Hclock2
      & Hinv2 & _ & Hcontrols2 & _).
  assert (Hmem2 : memory sys2 = memory sys1) by reflexivity.
  assert (Hround2 : scalar_exact_board_ram_outcome_round ram disk sectors
    (one_tick_input sys1 1) sys1 h1 first false sys2 h2 final trace2
    (mkHartMacroObservation HRetired [ram_read_txn (sys_ram sys1) RFetch (hart_pc h1, W2)])).
  { constructor; [exact Hlabel2|exact Hobs2|exact Hclock2|exact Hinv2|exact Hcontrols2]. }
  exists filled, sys1, h1, trace1, sys2, h2, final, trace2.
  split; [exact Hhart1|]. split; [reflexivity|].
  split; [|exact (conj Hinv2 (eq_trans Hmem2 Hmem1))].
  eapply ScalarRamOutcomeScheduleNext.
  - change (sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s (memory sys) false first (memory sys1) trace1).
    rewrite Hmem1. exact Hsail1.
  - constructor; [exact Hlabel1|exact Hobs1|exact Hclock1|exact Hinv1|exact Hcontrols1].
  - assert (Htrace2 : [ram_read_txn (sys_ram sys1) RFetch (hart_pc h1, W2)] =
        [ram_read_txn ram RFetch (next_pc, W2)]) by (rewrite Hram1, Hpc1; reflexivity).
    rewrite Htrace2 in Hround2.
    eapply ScalarRamOutcomeScheduleNext; [|exact Hround2|constructor].
    change (sail_macro_step (sail_scalar_physical_effects board) 1 false (fun _ => true)
      first (memory sys1) false final (memory sys2) trace2).
    rewrite Hmem2. exact Hsail2.
Qed.
