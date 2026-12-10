(** * Slot 16 whole-round certificate for a compressed zero instruction *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule ClockBridge PCBridge JumpAlignment
  IrqEquivTimerProfile TrapEquivEntry ScalarAccessUpdateMipRegisterFrame
  ScalarAccessPmpcfgFetchRegisterFrame ScalarAccessPendingSetSlot16Trace
  ScalarAccessCompressedIllegalActiveSlot16Trace RvcAddiComposition
  ScalarAccessOrdinaryIllegalSlot16Trace ScalarAccessUpdateMipSlot16Trace
  ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Notation zero_half := (Z_to_bv 16 0).

Theorem sail_scalar_certify_exact_board_machine_compressed_zero_round_from_phases
    ram_size i s s_irq (mem : SailPhysicalMemory) ti t_dispatch t_reenter t_fetch dest :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  input_tick i = (fun _ => true) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  ST.register_lookup sail_r_misa sampled = rva20s64_misa ->
  sail_run effects (Sail.dispatchInterrupt ST.Machine) (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
    (sampled, mem) false (sampled, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (sampled, mem)
    (ST.F_RVC zero_half) (sampled, mem) t_fetch ->
  Forall scalar_pmp_slot16_event_safe t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s) (Z_to_bv 64 (exception_code ExcIllegalInstr)) =
    Some dest ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros board effects sampled Htick HS Hupdate Hactive Htrigger Hpriv Hmisa
    Hdispatch Hreenter Hfetch Hsafe_fetch Help Hvec.
  pose proof (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti HS Hupdate)
    as HS_sampled.
  pose proof (sail_scalar_sample_after_update_mip_preserves_privilege board s mem s_irq ti
    HS Hupdate) as Hsampled_priv.
  assert (Hpriv_sampled : ST.register_lookup sail_priv_reg sampled = ST.Machine).
  { unfold sampled. rewrite Hsampled_priv. exact Hpriv. }
  assert (Help_sampled : ST.register_lookup (ST.R_bitvector_1 ST.elp) sampled = ('b"0")).
  { unfold sampled. rewrite (sail_scalar_sample_after_update_mip_register_frame
      board s mem s_irq ti (ST.R_bitvector_1 ST.elp) HS eq_refl eq_refl Hupdate). exact Help. }
  pose proof (sail_scalar_dispatch_machine_slot16_safe_trace board sampled mem _ _ _
    HS_sampled Hdispatch) as Hsafe_dispatch.
  rewrite <- Hpriv_sampled in Hdispatch, Hreenter.
  assert (HC : sail_misa_c_enabled sampled).
  { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa sampled) = Z_to_bv 1 1).
    rewrite Hmisa. apply bv_eq. reflexivity. }
  destruct (sail_scalar_active_compressed_illegal_slot16_safe_run board mem sampled sampled
    (input_step_no i) zero_half t_dispatch t_reenter t_fetch HC
    (sail_decode_exact_illegal_zero_slot16_safe sampled Hmisa)
    Hdispatch Hreenter Hfetch Hsafe_dispatch Hsafe_fetch Help_sampled)
    as (tb & Hbody & Hsafe_body).
  set (execution := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 2)).
  set (info := active_rvc_redirect_info zero_half sampled
    (ST.C_ILLEGAL zero_half) (ST.C_ILLEGAL zero_half) false) in *.
  assert (Hpriv_execution : ST.register_lookup sail_priv_reg execution = ST.Machine).
  { unfold execution, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (HS_execution : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa execution))
    ('b"1") = true).
  { unfold execution, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hvec_execution : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg execution)
      (Z_to_bv 64 (exception_code ExcIllegalInstr)) = Some dest).
  { unfold execution, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other by reflexivity.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      sail_mtvec_reg HS eq_refl eq_refl Hupdate). exact Hvec. }
  assert (Hactive_execution : ST.register_lookup SailPostlude.sail_hart_state_reg execution = ST.HART_ACTIVE tt).
  { unfold execution, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other by reflexivity.
    now rewrite sample_retirement_lookup_other by reflexivity. }
  assert (Htrigger_execution :
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg execution = None).
  { unfold execution, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other by reflexivity.
    now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_scalar_illegal_instruction_ordinary_handler_slot16_safe_run board mem execution PrivM
    info dest Hpriv_execution HS_execution Hvec_execution Hactive_execution Htrigger_execution)
    as (trapped & th & Hhandler & Hsafe_handler & Hafter & Hno_trigger).
  pose proof (sail_scalar_update_mip_slot16_safe_trace board s mem tt (s_irq, mem) ti HS Hupdate) as Hsafe_update.
  exact (sail_scalar_fixed_clock_illegal_round_slot16_safe ram_size i s mem s_irq execution trapped
    info ti tb th Htick Hupdate Hactive Hbody Hhandler Hafter Hno_trigger
    Hsafe_update Hsafe_body Hsafe_handler).
Qed.
