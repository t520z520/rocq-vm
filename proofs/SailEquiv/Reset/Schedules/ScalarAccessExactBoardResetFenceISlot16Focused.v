(** * Focused slot-16 safety for a cold-reset FENCE.I round *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIGeneratedDecode.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro MacroSchedule SailScalarPhysicalBus ClockBridge
  PCBridge SailPostlude BareFetch IrqEquivUpdateFull
  ScalarAccessBoardFenceIDecodeCompleteFocused
  ScalarAccessBoardFenceIEncoding ScalarAccessBoardFenceIFieldsDecode
  ActiveOpImm FetchWordAgreement
  ScalarAccessActiveBaseSlot16Trace ScalarAccessInterruptSlot16Trace
  ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16RetiredRoundCertificate
  ScalarAccessExactBoardResetAlignedFetchSlot16
  ScalarAccessExactBoardResetDispatchSlot16
  SailPhysicalBus SailBoardInputs HartStateEquiv ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16CertifiedRound
  ScalarAccessPmpSlot16CertifiedSchedule.
Import ListNotations.
Open Scope Z_scope.

Local Lemma fencei_extract_low_two n (v : word32) :
  (2 <= n)%N -> bv_extract 0 2 (bv_extract 0 n v) = bv_extract 0 2 v.
Proof.
  intro Hwidth. apply bv_eq. rewrite !bv_extract_unsigned.
  unfold bv_wrap, bv_modulus. apply Z.bits_inj. intro k.
  destruct (Z_lt_ge_dec k 0); [now rewrite !Z.testbit_neg_r|].
  destruct (Z_lt_ge_dec k (Z.of_N 2));
    [|rewrite !Z.mod_pow2_bits_high by lia; reflexivity].
  rewrite !Z.mod_pow2_bits_low by lia.
  rewrite !Z.shiftr_spec by lia.
  rewrite Z.mod_pow2_bits_low by lia.
  rewrite Z.shiftr_spec by lia. f_equal. lia.
Qed.

Local Lemma fencei_raw_low_bits_focused raw :
  decode32 raw = Some I_FenceI ->
  bv_extract 0 2 raw = Z_to_bv 2 3.
Proof.
  intro Hdecode.
  pose proof (proj1 (scalar_fencei_source_decode_iff_fields_focused raw)
    Hdecode) as Hfields.
  rewrite Hfields.
  set (imm := bv_extract 20 12 raw).
  set (rs1 := bv_extract 15 5 raw).
  set (rd := bv_extract 7 5 raw).
  destruct (scalar_fencei_fields_projections imm rs1 rd) as [Hop _].
  rewrite <- (fencei_extract_low_two 7 _ ltac:(lia)), Hop.
  apply bv_eq. vm_compute. reflexivity.
Qed.

Local Lemma fencei_fields_execute board s mem imm rs rd :
  sail_run (sail_scalar_physical_effects board)
    (Sail.execute (scalar_fencei_fields_instruction imm rs rd))
    (s, mem) Sail.RETIRE_SUCCESS (s, mem)
    [SI.IEvent (SI.Barrier ST.Barrier_RISCV_i) tt].
Proof.
  change (Sail.execute (scalar_fencei_fields_instruction imm rs rd)) with
    (Sail.execute_FENCEI imm (ST.Regidx rs) (ST.Regidx rd)).
  unfold Sail.execute_FENCEI, ST.Defs.sail_barrier.
  econstructor; [reflexivity | constructor].
Qed.

Local Theorem fencei_raw_active_slot16_safe_run board step_no s mem
    raw fetched reentrant t_dispatch t_reenter t_fetch :
  let imm := bv_extract 20 12 raw in
  let rs := bv_extract 15 5 raw in
  let rd := bv_extract 7 5 raw in
  decode32 raw = Some I_FenceI ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_dispatch ->
  Forall scalar_pmp_slot16_event_safe t_dispatch ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
    (s, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  Forall scalar_pmp_slot16_event_safe t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.run_hart_active step_no) (s, mem)
    (ST.Step_Execute
      (ST.Retire_Success tt,
       active_base_instruction_info s raw (scalar_fencei_fields_instruction imm rs rd)
         reentrant))
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), mem) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros imm rs rd Hsource Hdispatch Hsafe_dispatch Hreenter Hfetch
    Hsafe_fetch Help.
  pose proof (proj1 (scalar_fencei_source_decode_iff_fields_focused raw)
    Hsource) as Hraw.
  change (raw = scalar_fencei_fields_word imm rs rd) in Hraw.
  pose proof (sail_scalar_breakpoint_reentrance_slot16_safe_trace _ _ _ _ _ _ _
    Hreenter) as Hsafe_reenter.
  set (instruction := scalar_fencei_fields_instruction imm rs rd).
  assert (Hdecode_eq : Sail.ext_decode raw = ST.returnM instruction).
  { rewrite (f_equal Sail.ext_decode Hraw). apply scalar_fencei_generated_fields_decode. }
  assert (Hdecode : sail_run (sail_scalar_physical_effects board)
      (Sail.ext_decode raw) (fetched, mem) instruction (fetched, mem) []).
  { rewrite Hdecode_eq. constructor. }
  set (execution := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  pose proof (fencei_fields_execute board execution mem imm rs rd) as Hexec.
  exact (sail_run_hart_active_scalar_base_slot16_safe
    (sail_scalar_physical_effects board)
    ltac:(intros T e [regs memory]; reflexivity)
    ltac:(reflexivity) ltac:(reflexivity)
    s mem fetched mem fetched mem execution mem step_no raw instruction
    reentrant t_dispatch t_reenter t_fetch []
    [SI.IEvent (SI.Barrier ST.Barrier_RISCV_i) tt]
    (outcome := ST.Retire_Success tt)
    Hdispatch Hreenter Hfetch Hdecode Help I Hexec
    Hsafe_dispatch Hsafe_reenter Hsafe_fetch ltac:(constructor)
    ltac:(repeat constructor)).
Qed.

Local Theorem certify_fencei_raw_slot16_round
    ram_size i s mem s_irq raw fetched reentrant ti t_dispatch t_reenter t_fetch :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  let priv := ST.register_lookup sail_priv_reg sampled in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  macro_ticks_once i ->
  decode32 raw = Some I_FenceI ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  Forall scalar_pmp_slot16_event_safe ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run effects (Sail.dispatchInterrupt priv)
    (sampled, mem) None (sampled, mem) t_dispatch ->
  Forall scalar_pmp_slot16_event_safe t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint priv)
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base raw)
    (fetched, mem) t_fetch ->
  Forall scalar_pmp_slot16_event_safe t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros board effects sampled priv body Htick Hdecode Hirq Hsafe_irq Hactive
    Hdispatch Hsafe_dispatch Hreenter Hfetch Hsafe_fetch Help Hbody Htrigger.
  destruct (fencei_raw_active_slot16_safe_run board (input_step_no i)
    sampled mem raw fetched reentrant t_dispatch t_reenter t_fetch Hdecode
    Hdispatch Hsafe_dispatch Hreenter Hfetch Hsafe_fetch Help)
    as (tb & Hrun & Hsafe_run).
  exact (sail_scalar_certify_retired_slot16_round ram_size i s mem s_irq body mem
    _ ti tb Htick Hirq Hactive Hrun Hbody Htrigger Hsafe_irq Hsafe_run).
Qed.


Local Lemma fencei_decode_is_not_rvc raw :
  decode32 raw = Some I_FenceI ->
  Sail.isRVC (@subrange_vec_dec 32 raw 15 0) = ST.returnM false.
Proof.
  intro Hdecode.
  apply sail_isRVC_base_word.
  rewrite sail_fetch_low16, fencei_extract_low_two by lia.
  exact (fencei_raw_low_bits_focused raw Hdecode).
Qed.

Theorem scalar_exact_board_reset_fencei_slot16_round_focused ram disk sectors :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  decode32 (ram_word32 ram (hart_pc h)) = Some I_FenceI ->
  scalar_pmp_slot16_round_safe 0x80000000
    (sail_board_macro_input 0x80000000 sys 0 false) s mem.
Proof.
  intros sys h s mem Hdecode.
  set (raw := ram_word32 ram (hart_pc h)).
  set (irq := sail_mip_before_callback s).
  set (sampled := sample_retirement_state irq).
  set (body := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)).
  pose proof (fencei_decode_is_not_rvc raw Hdecode) as Hbase.
  destruct (scalar_exact_board_reset_aligned_fetch_safe_run ram disk sectors Hbase)
    as (tf & Hfetch & Hsafe_fetch).
  destruct (scalar_exact_board_reset_slot16_dispatch_phases ram disk sectors)
    as (ti & td & treenter & Hupdate & Hsafe_update & Hactive_irq & _ &
      Hdispatch & Hsafe_dispatch & Hreenter).
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors
    ltac:(lia)) as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s 0 false Hboundary)
    as (_ & _ & _ & Hsample & _ & _ & _ & _).
  assert (Hpriv : ST.register_lookup sail_priv_reg sampled = ST.Machine)
    by exact (R_hart_privilege h sampled Hsample).
  assert (Hactive : ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt).
  { unfold body, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    exact (R_hart_active h sampled Hsample eq_refl). }
  assert (Htrigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None).
  { unfold body, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    exact (R_hart_no_trigger_index h sampled Hsample). }
  eapply (certify_fencei_raw_slot16_round 0x80000000
    (sail_board_macro_input 0x80000000 sys 0 false) s mem irq raw
    sampled false ti td treenter tf).
  - intros []; reflexivity.
  - exact Hdecode.
  - exact Hupdate.
  - exact Hsafe_update.
  - exact Hactive_irq.
  - cbn zeta. fold sampled. rewrite Hpriv. exact Hdispatch.
  - exact Hsafe_dispatch.
  - cbn zeta. fold sampled. rewrite Hpriv. exact Hreenter.
  - exact Hfetch.
  - exact Hsafe_fetch.
  - exact (R_hart_no_landing_pad h sampled Hsample).
  - exact Hactive.
  - exact Htrigger.
Qed.

Corollary scalar_exact_board_reset_fencei_actual_slot16_safe_focused
    ram disk sectors waiting final final_mem trace :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  decode32 (ram_word32 ram (hart_pc scalar_board_reset_hart)) = Some I_FenceI ->
  sail_macro_step (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
    0 false (fun _ => true) s mem waiting final final_mem trace ->
  Forall scalar_pmp_slot16_event_safe trace /\ scalar_pmp_slot16_not_tor_locked final.
Proof.
  intros sys s mem Hdecode Hrun.
  exact (scalar_pmp_slot16_certified_reset_round_preserves_guard
    0x80000000 (sail_board_macro_input 0x80000000 sys 0 false) mem
    waiting final final_mem trace Hrun
    (scalar_exact_board_reset_fencei_slot16_round_focused ram disk sectors Hdecode)).
Qed.
