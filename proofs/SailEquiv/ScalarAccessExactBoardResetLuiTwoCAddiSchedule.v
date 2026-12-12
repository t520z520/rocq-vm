(** Three typed retirements from the same exact reset boundary. *)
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
  ScalarAccessSourceBoardMacro ScalarAccessExactBoardBareColdAlignedRvcMatchedRound
  BareFetch RamChunks RvcDecode RvcAddiComposition DecodedBaseALU RvcEquiv_AluMacro
  ScalarAccessBoardDispatchRvcWrite PCBridge ClockBridge TryStepSuccess
  IrqEquivUpdateFull PrivEquiv_MretSretMacro XRegBridge
  DecodeEquiv_Upper ExecEquiv_Upper
  ScalarAccessBoardExactPmaRamOutcomeScheduleAppend
  ScalarAccessExactBoardResetLuiCAddiSchedule ScalarAccessExactBoardResetLuiCAddiSourceFacts.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition one_tick_input sys (n : Z) : macro_input :=
  {| input_irqs := derive_irqs board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := n;
     input_exit_wait := false; input_tick := fun _ => true |}.

Theorem scalar_exact_board_reset_lui_two_c_addi_schedule
    `{FloatOps} ram disk sectors (uimm : bv 20) (rd_lui : reg_id)
    (half2 half3 : word16) (imm2 imm3 : bv 6) (rd2 rd3 : reg_id) :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4) in
  let first := tick_clock_state (successful_try_step_state (sail_xwrite entry rd_lui (upper_imm uimm))) in
  let pc2 := Z_to_bv 64 0x80000004 in
  let pc3 := Z_to_bv 64 0x80000006 in
  ram_word32 ram (hart_pc h) = encode_upper ST.LUI uimm rd_lui ->
  ram_half ram pc2 = half2 ->
  ram_half ram pc3 = half3 ->
  rvc_ci_fields half2 imm2 rd2 ->
  rvc_ci_fields half3 imm3 rd3 ->
  ST.Regidx rd2 <> ST.Regidx rvc_x0 ->
  ST.Regidx rd3 <> ST.Regidx rvc_x0 ->
  exists sys1 trace1 sys2 second trace2 sys3 h3 final trace3,
    scalar_exact_board_ram_outcome_schedule ram disk sectors sys h s
      [one_tick_input sys 0; one_tick_input sys1 1; one_tick_input sys2 2]
      [(false, first, memory sys1, trace1); (false, second, memory sys2, trace2);
       (false, final, memory sys3, trace3)]
      [mkHartMacroObservation HRetired (fetch32_txns ram (hart_pc h));
       mkHartMacroObservation HRetired [ram_read_txn ram RFetch (pc2, W2)];
       mkHartMacroObservation HRetired [ram_read_txn ram RFetch (pc3, W2)]] sys3 h3 /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sys3 h3 final /\
    memory sys3 = memory sys.
Proof.
  intros sys h s sampled entry first pc2 pc3 Hword Hhalf2 Hhalf3
    Hfields2 Hfields3 Hnonzero2 Hnonzero3.
  destruct (scalar_exact_board_reset_lui_c_addi_schedule ram disk sectors uimm rd_lui
    half2 imm2 rd2 Hword Hhalf2 Hfields2 Hnonzero2)
    as (filled & sys1 & h1 & trace1 & sys2 & h2 & second & trace2 & Hh1 & Hh2 &
      Hprefix & Hinv2 & Hmem2).
  set (body2 := RvcBaseALU (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm2) rd2)).
  pose proof (scalar_exact_board_reset_lui_c_addi_source_facts filled rd_lui (upper_imm uimm)
    (ram_half (sys_ram sys1) (hart_pc h1)) body2 rd2) as Hfacts.
  cbv zeta in Hfacts.
  rewrite <- Hh1 in Hfacts.
  unfold body2 in Hfacts.
  rewrite <- Hh2 in Hfacts.
  destruct Hfacts as (Hpc & Hwait & Hpriv & Hbare & Hlegal & Halign & Hrange & Hpmp & Hirq).
  assert (Hram2 : sys_ram sys2 = ram).
  { transitivity (sys_ram sys).
    - exact (f_equal sail_main_ram Hmem2).
    - reflexivity. }
  assert (Hhalf3_here : ram_half (sys_ram sys2) (hart_pc h2) = half3).
  { rewrite Hram2, Hpc. exact Hhalf3. }
  pose proof (scalar_rvc_c_addi_encoding half3 imm3 rd3 Hfields3 Hnonzero3) as Hencoding.
  rewrite <- Hhalf3_here in Hencoding.
  set (body3 := RvcBaseALU (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm3) rd3)).
  set (ic := icache_insert_half (hart_icache h2) (hart_pc h2)
    (ram_half (sys_ram sys2) (hart_pc h2))).
  set (h3 := set_sbuf (retire_rvc_body h2 body3 rd3 (hart_tlb h2) ic) []).
  set (sys3 := scalar_source_board_tick (scalar_source_board h3 sys2 (sys_ram sys2))).
  destruct (scalar_exact_board_rvc_matched_round_from_either_bare_fetch ram disk sectors
    sys2 h2 second 2 (ST.C_ADDI (imm3, ST.Regidx rd3)) body3 rd3 Hinv2 Hwait
    (Hirq _ _) Hpriv Hencoding Hbare Hlegal (or_intror (conj Halign (conj Hrange Hpmp))))
    as (final & trace3 & Hlabel & Hrun & Hobs & Hclock & Hinv3 & _ & Hcontrols & _).
  assert (Hmem3 : memory sys3 = memory sys2) by reflexivity.
  assert (Htrace : [ram_read_txn (sys_ram sys2) RFetch (hart_pc h2, W2)] =
    [ram_read_txn ram RFetch (pc3, W2)]) by (rewrite Hram2, Hpc; reflexivity).
  rewrite Htrace in Hlabel.
  set (observation := mkHartMacroObservation HRetired [ram_read_txn ram RFetch (pc3, W2)]).
  assert (Hround : scalar_exact_board_ram_outcome_round ram disk sectors (one_tick_input sys2 2)
    sys2 h2 second false sys3 h3 final trace3 observation).
  { constructor.
    - exact Hlabel.
    - exact Hobs.
    - exact Hclock.
    - exact Hinv3.
    - exact Hcontrols. }
  assert (Htail : scalar_exact_board_ram_outcome_schedule ram disk sectors sys2 h2 second
    [one_tick_input sys2 2] [(false, final, memory sys3, trace3)] [observation] sys3 h3).
  { eapply ScalarRamOutcomeScheduleNext; [|exact Hround|constructor].
    change (sail_macro_step (sail_scalar_physical_effects board) 2 false (fun _ => true)
      second (memory sys2) false final (memory sys3) trace3).
    rewrite Hmem3. exact Hrun. }
  exists sys1, trace1, sys2, second, trace2, sys3, h3, final, trace3.
  split; [|exact (conj Hinv3 (eq_trans Hmem3 Hmem2))].
  exact (scalar_exact_board_ram_outcome_schedule_append ram disk sectors
    _ _ _ _ _ _ _ _ _ _ _ _ _ Hprefix Htail).
Qed.
