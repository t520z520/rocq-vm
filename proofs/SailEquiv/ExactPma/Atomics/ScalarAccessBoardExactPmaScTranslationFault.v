(** * Exact-PMA replay of every aligned SC data translation fault *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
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
  ScalarAccessBoardExactPmaWalkAddressTrap ScalarAccessBoardExactPmaScWalkTrap
  ScalarAccessBoardExactPmaAtomicTranslationFault ScalarAccessBoardAlignedStoreTranslationTrap.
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

Definition scalar_exact_board_sc_translation_fault_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw aw aq rl rd rs1 rs2 fetched trace,
    bv_extract 0 7 raw = Z_to_bv 7 0x2F /\
    decode32 raw = Some (I_SC aw aq rl rd rs1 rs2) /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    forall sys h txns tlb ic,
      related sys h s -> mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      let cs := hart_csr h in
      let va := read_xreg h rs1 in
      is_aligned va (atomic_width_to_access aw) = true /\
      exists walk exc,
        translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk (TransFault exc) /\
        bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
          walk (sys_ram sys) (sys_ram sys)).

Theorem scalar_exact_board_sc_translation_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_sc_translation_fault_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (_ & _ & Hactive & Hdispatch & raw & aw & aq & rl & rd & rs1 & rs2 & fetched & tf & Hop & Hdecode &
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
  destruct Hmatch as (Hsource_fetch & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  destruct (Hpolicy sys h txns tlb ic Hrelated eq_refl Hsource_fetch)
    as (Halign & walk & source_exc & Htranslation & Hwalk).
  assert (Hcause : exists page : bool, source_exc =
    if page then ExcStorePageFault else ExcStoreAccessFault).
  { destruct (scalar_store_direct_translation_fault_kind cfg (hart_csr h) tlb (hart_priv h)
      AccStore (read_xreg h rs1) walk source_exc Htranslation) as [Hpage|Haccess].
    - exists true. exact Hpage.
    - exists false. exact Haccess. }
  destruct Hcause as [page ->].
  rewrite Hdecode in Hsource_fetch.
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (sail_insn := ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1,
    width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd)).
  set (va := read_xreg h rs1).
  set (exc := if page then ExcStorePageFault else ExcStoreAccessFault).
  set (exception := if page then ST.E_SAMO_Page_Fault tt else ST.E_SAMO_Access_Fault tt).
  assert (Hkind : scalar_address_exception exc exception) by (destruct page; constructor).
  set (code := exception_code exc).
  set (htrap := apply_trap h_read false code va).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  assert (Hdecode_sail : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
    fetched sail_insn fetched []).
  { rewrite (scalar_decoded_sc_sail_decode raw aw aq rl rd rs1 rs2 Hop Hdecode). constructor. }
  assert (Htranslated : translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccStore) = true).
  { inversion Htranslation; assumption. }
  assert (Hmask : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccStore)).
  { apply Hpmm. intro Hmachine. unfold translation_active in Htranslated.
    now rewrite Hmachine in Htranslated. }
  assert (Hwalk_trace : Forall scalar_ram_load_store_success walk).
  { exact (scalar_sail_board_fault_translation_trace_success 0x80000000 0 (hart_csr h) tlb
      (hart_priv h) AccStore va walk exc (sys_ram sys) ltac:(lia) Htranslation Hwalk). }
  destruct (scalar_exact_board_address_trap_from_fetch_and_walk 0x80000000 sys h s (input_step_no i)
    raw txns walk tlb ic (I_SC aw aq rl rd rs1 rs2) sail_insn va exc exception
    Hboundary Hwait Hnone
    ltac:(split; [exact Hsource_fetch|]; split; [exact Hbus|];
      exists fetched, tf, []; exact (conj Hfetch (conj Hdecode_sail (conj Hcache Hframe))))
    Hwalk (proj2 (@Forall_app BusTxn scalar_ram_load_store_success txns walk) (conj Htrace Hwalk_trace))
    Hkind
    ltac:(intros body Hbody Hcontrols Hbody_cache HS;
      assert (Hexact_controls : scalar_exact_board_sv39_controls 0x80000000 body);
      [eapply scalar_exact_board_sv39_controls_frame;
        [|exact (scalar_exact_boundary_controls _ _ _ _ Hboundary)];
        intros r Hr; apply Hcontrols; unfold scalar_exact_board_sv39_control_registers in Hr;
        unfold scalar_board_control_registers; cbn [In] in Hr |- *; tauto|];
      destruct (scalar_exact_board_atomic_translation_fault 0x80000000 h_read body
        (sys_rom sys) (sys_ram sys) AccStore va (ST.StoreConditional (aq, rl, ST.Data)) walk exc
        ltac:(lia) Hbody Hbody_cache Hexact_controls Hpaging Hsatp Hlegal (Sv39AtomicPermSC aq rl)
        Htranslation Hwalk) as (reported & ttranslate & Hreported & Htranslate & Hproject);
      assert (Hsame : reported = exception)
        by (unfold exc, exception in *; destruct page; inversion Hreported; reflexivity);
      subst reported;
      exact (sail_board_sc_sv39_translation_fault_with_walk board h_read body (sys_rom sys) (sys_ram sys)
        aw aq rl rs1 rs2 rd exception ttranslate walk Hbody
        (scalar_paging_registers_from_hart h_read body _ Hbody Hpaging Hsatp) Hstatus HS
        (scalar_board_controls_frame_pmm s body _ Hcontrols Hmask) Htranslated Halign Htranslate Hproject))
    ltac:(intros Hfetch_source;
      exact (scalar_source_atomic_translation_fault_with_walk cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) h (I_SC aw aq rl rd rs1 rs2) aw rs1 AccStore true txns walk 4 raw tlb ic exc
        Hwait Hnone Hfetch_source (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary)
        ltac:(cbn [scalar_atomic_source_access]; repeat split) Halign Htranslation))
    Hepc Hsd (fun _ => Hnonguest) (Hvec code))
    as (final & trace & _ & Hsail & _ & [[Hschedule _ _] _] & Hfinal & _).
  exists sys_final, htrap, final, trace. split; [exact Hschedule|]. split; [exact Hsail|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hfinal].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
    unfold htrap, apply_trap, take_trap. cbn beta zeta.
    destruct (_ && _); exact Hicache.
Qed.

End Replay.
