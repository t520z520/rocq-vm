(** * A slot-16-safe FENCE.I round from actual fetch and scheduling phases *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro MacroSchedule
  SailScalarPhysicalBus ClockBridge PCBridge ScalarAccessBoardFenceIRawActiveSlot16
  ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessPmpSlot16RetiredRoundCertificate.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem sail_scalar_certify_fencei_raw_slot16_round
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
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  Forall scalar_pmp_slot16_event_safe t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros board effects sampled priv body Htick Hdecode Hirq Hsafe_irq Hactive
    Hdispatch Hsafe_dispatch Hreenter Hfetch Hsafe_fetch Help Hbody Htrigger.
  destruct (sail_scalar_fencei_raw_active_slot16_safe_run board (input_step_no i)
    sampled mem raw fetched reentrant t_dispatch t_reenter t_fetch Hdecode Hdispatch
    Hsafe_dispatch Hreenter Hfetch Hsafe_fetch Help) as (tb & Hrun & Hsafe_run).
  exact (sail_scalar_certify_retired_slot16_round ram_size i s mem s_irq body mem
    _ ti tb Htick Hirq Hactive Hrun Hbody Htrigger Hsafe_irq Hsafe_run).
Qed.
