(** * Slot 16 safety for every actual cold-reset FENCE.I round *)
From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs MacroSchedule PCBridge
  ClockBridge IrqEquivUpdateFull HartStateEquiv BareFetch
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardFenceIRawNonCompressed
  ScalarAccessBoardFenceIRawSlot16Round ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedRound
  ScalarAccessExactBoardResetAlignedFetchSlot16 ScalarAccessExactBoardResetDispatchSlot16.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_fencei_slot16_round ram disk sectors :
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
  pose proof (scalar_fencei_decode_is_not_rvc raw Hdecode) as Hbase.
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
  eapply (sail_scalar_certify_fencei_raw_slot16_round 0x80000000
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

Corollary scalar_exact_board_reset_fencei_actual_slot16_safe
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
    (scalar_exact_board_reset_fencei_slot16_round ram disk sectors Hdecode)).
Qed.
