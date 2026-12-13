(** * Exact sampled LR round for every aligned source operand outcome *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv IrqEquivUpdateFull
  MacroSchedule ICacheBoundary ScalarAccessPointerMask ScalarAccessBoardControls
  ScalarAccessBoardTranslationProfile ScalarAccessOrdinaryTrapHandler ScalarAccessLrScRawDecode
  ScalarPagingProfilePreservation ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro
  ScalarAccessSourceRamTrace ScalarAccessBoardSourceTranslationFault
  ScalarAccessAtomicNoncanonicalFault Sv39EquivAtomicPermission
  ScalarAccessBoardExactPmaWalkAddressTrap ScalarAccessBoardExactPmaLrWalkedFault
  ScalarAccessBoardExactPmaAtomicTranslationFault ScalarAccessBoardExactPmaAtomicSourceCases
  ScalarAccessBoardExactPmaLr ScalarAccessBoardExactPmaLrProtectionTrap LrScEquiv StoreBuffer.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context {H : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_lr_aligned_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw aw aq rl rd rs1 fetched trace,
    bv_extract 0 7 raw = Z_to_bv 7 0x2F /\
    decode32 raw = Some (I_LR aw aq rl rd rs1) /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    forall sys h,
      related sys h s -> mem = board_memory sys ->
      (effective_priv (hart_csr h) (hart_priv h) AccLoad = PrivM ->
        scalar_pmm_disabled s PrivM) /\
      is_aligned (read_xreg h rs1) (atomic_width_to_access aw) = true).

Theorem scalar_exact_board_lr_aligned_round i sys h s :
  related sys h s ->
  scalar_exact_board_lr_aligned_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (_ & _ & Hactive & Hdispatch & raw & aw & aq & rl & rd & rs1 & fetched & tf & Hop & Hdecode &
     Hactual & Hpolicy).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  assert (Hwait : hart_wait h = false)
    by exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Hpc & Hepc & Hsd & Hnonguest & Hvec & Hpmm).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched tf
    Hboundary Hpaging Hsatp Hlegal Hcoherent Hpc Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & Hicache).
  pose proof Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  destruct (Hpolicy sys h Hrelated eq_refl) as (Hmachine & Halign).
  set (va := read_xreg h rs1).
  set (w := atomic_width_to_access aw).
  set (eff := effective_priv (hart_csr h) (hart_priv h) AccLoad).
  pose proof (Hpmm eff Hmachine) as Hmask.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  destruct (scalar_exact_board_aligned_atomic_source_cases 0x80000000 0 (hart_csr h) tlb
    (hart_priv h) AccLoad true va aw (sys_ram sys) Hsize (or_introl (conj eq_refl eq_refl)) Halign)
    as (walk & outcome & Htranslate & Hwalk & Hwalk_trace & Hcases).
  assert (Hfinish : forall h' final trace,
    let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
    hart_icache h' = ic ->
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' ->
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace ->
    R_scalar_exact_board_boundary 0x80000000 sys' h' final ->
    exists sys' h' final trace,
      clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
      sail_macro_step handle (input_step_no i) false (fun _ => true)
        s (board_memory sys) false final (board_memory sys') trace /\
      related sys' h' final).
  {
    intros h' final trace sys' Hcache' Hschedule Hrun Hfinal.
    exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
    split.
    - eapply rt_trans; [exact Hreach|].
      now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
    - split; [|exact Hfinal].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
      now rewrite Hcache'.
  }
  destruct outcome as [pa tlb_data|exc].
  - destruct Hcases as (_ & [Hdenied|(Hpmp & Hrange & _)]).
    + set (code := exception_code ExcLoadAccessFault).
      set (h' := apply_trap (set_icache (set_tlb h tlb_data) ic) false code va).
      destruct (scalar_exact_board_aligned_lr_protection_trap_from_fetch sys h s (input_step_no i)
        raw aw aq rl rs1 rd tlb ic pa tlb_data txns walk fetched tf
        Hop Hdecode Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal Hmask
        Halign Htranslate Hwalk Hdenied Hepc Hsd (fun _ => Hnonguest) (Hvec code))
        as (final & trace & _ & Hrun & _ & [[Hschedule _ _] _] & Hfinal).
      refine (Hfinish h' final trace _ Hschedule Hrun Hfinal).
      unfold h', apply_trap, take_trap. cbn beta zeta. destruct (_ && _); reflexivity.
    + destruct (scalar_exact_board_lr_from_matched_fetch 0x80000000 sys h s (input_step_no i)
        raw aw aq rl rd rs1 tlb tlb_data ic txns walk pa fetched tf
        Hsize Hboundary Hwait Hnone Hop Hdecode Hsource Hbus Hfetch Hcache Hframe Htrace
        Hpaging Hsatp Hstatus Hlegal Hmask Halign Htranslate Hwalk Hrange Hpmp)
        as (final & trace & _ & Hrun & _ & [[Hschedule _ _] _] & Hfinal).
      set (value := vm_lr_return aw (sail_lr_load_value (sys_ram sys) pa w)).
      set (h' := set_sbuf (retire_to
        (write_xreg (set_reservation (set_icache (set_tlb h tlb_data) ic) (Some pa)) rd value)
        (bv_add_Z (hart_pc h) 4)) []).
      refine (Hfinish h' final trace _ Hschedule Hrun Hfinal).
      unfold h', retire_to, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); reflexivity.
  - assert (Hexception : exists exception, scalar_address_exception exc exception).
    { change (exc = ExcLoadPageFault \/ exc = ExcLoadAccessFault) in Hcases.
      destruct Hcases as [Hpage | Haccess]; subst exc; eexists; constructor. }
    destruct Hexception as (exception & Hkind).
    rewrite Hdecode in Hsource.
    set (h_read := set_icache (set_tlb h tlb) ic).
    set (sail_insn := ST.LOADRES (aq, rl, ST.Regidx rs1, width_bytes_Z w, ST.Regidx rd)).
    set (code := exception_code exc).
    set (h' := apply_trap h_read false code va).
    assert (Hdecode_sail : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched sail_insn fetched []).
    { rewrite (scalar_decoded_lr_sail_decode raw aw aq rl rd rs1 Hop Hdecode). constructor. }
    destruct (scalar_exact_board_address_trap_from_fetch_and_walk 0x80000000 sys h s (input_step_no i)
      raw txns walk tlb ic (I_LR aw aq rl rd rs1) sail_insn va exc exception
      Hboundary Hwait Hnone
      ltac:(split; [exact Hsource|]; split; [exact Hbus|];
        exists fetched, tf, []; exact (conj Hfetch (conj Hdecode_sail (conj Hcache Hframe))))
      Hwalk ltac:(apply Forall_app; exact (conj Htrace Hwalk_trace))
      Hkind
      ltac:(intros body Hbody Hcontrols Hbody_cache HS;
        assert (Hexact_controls : scalar_exact_board_sv39_controls 0x80000000 body);
        [eapply scalar_exact_board_sv39_controls_frame;
          [|exact (scalar_exact_boundary_controls _ _ _ _ Hboundary)];
          intros r Hr; apply Hcontrols; unfold scalar_exact_board_sv39_control_registers in Hr;
          unfold scalar_board_control_registers; cbn [In] in Hr |- *; tauto|];
        destruct (scalar_exact_board_atomic_translation_fault 0x80000000 h_read body
          (sys_rom sys) (sys_ram sys) AccLoad va (ST.LoadReserved (aq, rl, ST.Data)) walk exc
          Hsize Hbody Hbody_cache Hexact_controls Hpaging Hsatp Hlegal (Sv39AtomicPermLR aq rl)
          Htranslate Hwalk) as (reported & ttranslate & Hreported & Htranslation & Hproject);
        assert (Hsame : reported = exception)
          by (destruct Hreported; inversion Hkind; reflexivity);
        subst reported;
        exact (sail_board_lr_translation_fault_body_projected board h_read body (board_memory sys)
          aw aq rl rs1 rd exception ttranslate walk Hbody
          (scalar_paging_registers_from_hart h_read body _ Hbody Hpaging Hsatp) Hstatus HS
          (scalar_board_controls_frame_pmm s body _ Hcontrols Hmask) Halign Htranslation Hproject))
      ltac:(intros Hfetch_source;
        exact (scalar_source_atomic_translation_fault_with_walk cfg (derive_irqs board sys 0)
          (clint_mtime (sys_clint sys)) h (I_LR aw aq rl rd rs1) aw rs1 AccLoad true txns walk 4 raw tlb ic exc
          Hwait Hnone Hfetch_source (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary)
          ltac:(cbn [scalar_atomic_source_access]; repeat split) Halign Htranslate))
      Hepc Hsd (fun _ => Hnonguest) (Hvec code))
      as (final & trace & _ & Hrun & _ & [[Hschedule _ _] _] & Hfinal & _).
    refine (Hfinish h' final trace _ Hschedule Hrun Hfinal).
    unfold h', apply_trap, take_trap. cbn beta zeta. destruct (_ && _); reflexivity.
Qed.

End Replay.
