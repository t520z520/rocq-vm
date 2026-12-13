(** * CSRRW mscratch from an actual exact-PMA sampled fetch *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv IrqEquivTimerProfile
  IrqEquivUpdateFull WfiBoundary MacroSchedule CsrComposition CsrEquiv_PlainRw
  ScalarAccessMscratchDecode ScalarAccessMscratchSourceStep ScalarAccessMscratchWriteback
  ScalarAccessSourceBoardMacro ScalarAccessBoardMscratch ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardControls ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaFetchFaultSchedule ICacheBoundary.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition mscratch_write_word rs1 rd :=
  encode_csr_reg plain_mscratch_addr rs1 rd ST.CSRRW.

Definition scalar_exact_board_mscratch_write_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  ST.register_lookup sail_priv_reg s = ST.Machine /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists rs1 rd fetched trace, sail_run handle (Sail.fetch tt)
    (sampled, mem) (ST.F_Base (mscratch_write_word rs1 rd)) (fetched, mem) trace).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_mscratch_write_round i sys h s :
  related sys h s ->
  scalar_exact_board_mscratch_write_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hmachine & Hdispatch & rs1 & rd & fetched & tf & Hactual).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hwait : hart_wait h = false) by exact (proj2 (proj2 (R_hart_wait h s Hhart)) Hactive).
  pose proof (R_hart_privilege _ _ Hhart) as Hpriv.
  assert (Hmachine_priv : hart_priv h = PrivM).
  { unfold R_privilege in Hpriv.
    change (ST.register_lookup SailPostlude.sail_priv_reg s = ST.Machine) in Hmachine.
    rewrite Hmachine in Hpriv. destruct (hart_priv h); try discriminate; reflexivity. }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s (mscratch_write_word rs1 rd)
    fetched tf Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & Hicache).
  pose proof (scalar_exact_board_boundary_misa _ _ _ _ Hboundary) as Hmisa_value.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa_value; reflexivity).
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware
    Hwaiting Hreservation Hzero Hmisa Hmhartid].
  set (irq := sail_mip_before_callback s).
  assert (Hzero_irq : scalar_board_clock_filters_clear irq).
  { unfold irq. destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear _ (ST.register_lookup sail_priv_reg irq) Hzero_irq)
    as [Hcycle Hretire].
  destruct (scalar_mscratch_write_available (hart_csr h) (read_xreg h rs1)) as (cs' & Hwrite).
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  change (fetch_instr_direct (board_to_platform_cfg board 0) h txns
    (FetchOk 4 (mscratch_write_word rs1 rd) (decode32 (mscratch_write_word rs1 rd)) tlb ic)) in Hsource.
  pose proof (proj1 (decode_mscratch_csr_reg_agrees_any rs1 rd ST.CSRRW)) as Hdecode.
  change (decode32 (mscratch_write_word rs1 rd) =
    Some (I_CSRReg CsrRW rd rs1 plain_mscratch_addr)) in Hdecode.
  rewrite Hdecode in Hsource.
  destruct (scalar_sail_board_csrrw_mscratch_checked_fetch 0x80000000 sys h s (input_step_no i)
    rs1 rd tlb ic txns cs' Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware HS
    Hwait Hnone Hmachine_priv Hwrite
    ltac:(intros Hsample Hsample_cache; split; [exact Hsource|]; split; [exact Hbus|];
      exists fetched, tf; exact (conj Hfetch (conj Hfetched_cache Hframe)))
    Htrace Hcycle Hretire)
    as (final & trace & _ & Hmacro & _ & Hround & Hhart_final & Hdevices_final &
      Hcache_final & Hmip_final & Hmhartid_final & _ & _ & _ & Hframe_final & Hwait_final & Hreserve_final).
  set (h' := set_sbuf (retire_to
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) cs')
      rd (scalar_csrrw_mscratch_old h rd)) (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  destruct Hround as [Hsource_steps _ _].
  exists sys', h', final, trace. split; [exact Hsource_steps|]. split; [exact Hmacro|].
  split.
  - eapply rt_trans; [exact Hreach|]. now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split.
    + change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
      unfold h', retire_to, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache.
    + constructor; try assumption.
      * intros hid Hhid.
        change (<[0%nat := h']> (sys_harts sys) !! hid = None).
        rewrite lookup_insert_ne by congruence. now apply Hsingle.
      * change (<[0%nat := h']> (sys_harts sys) !! 0%nat = Some h'). apply lookup_insert_eq.
      * exact (R_hart_sbuf_nil _ _ Hhart_final).
      * eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
        intros r Hin. apply Hframe_final.
        unfold scalar_exact_board_sv39_control_registers in Hin.
        unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto.
      * exact (Hreserve_final Hreservation).
      * exact (scalar_board_clock_filters_preserved s final Hframe_final Hzero).
      * exact (scalar_board_silent_schedule_preserves_misa board sys sys' Hsource_steps Hmisa).
      * exact (eq_trans Hmhartid_final Hmhartid).
Qed.

End Replay.
