(** * Complete sampled replay of a naturally aligned store-conditional *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv IrqEquivUpdateFull
  MacroSchedule ICacheBoundary ScalarAccessPointerMask ScalarAccessBoardControls
  ScalarAccessBoardTranslationProfile ScalarAccessOrdinaryTrapHandler ScalarAccessLrScRawDecode
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro
  ScalarAccessSourceRamTrace ScalarAccessBoardSourceTranslationFault
  ScalarAccessAtomicNoncanonicalFault Sv39EquivAtomicPermission
  ScalarAccessBoardExactPmaWalkAddressTrap ScalarAccessBoardExactPmaScWalkTrap
  ScalarAccessBoardExactPmaAtomicTranslationFault ScalarAccessBoardAlignedStoreTranslationTrap
  ScalarAccessBoardExactPmaAtomicSourceCases ScalarAccessBoardExactPmaScProtectionTrap
  ScalarAccessBoardExactPmaSc LrScEquiv Sv39EquivPmpScan.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

(** Pair the already matched fetch with the source-selected translation
    fault, regardless of which translation branch produced it. *)
Local Lemma scalar_exact_board_sc_translation_fault_from_fetch `{FloatOps} sys h s step_no
    raw aw aq rl rd rs1 rs2 tlb ic txns fetched tf walk exc :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := read_xreg h rs1 in
  let code := exception_code exc in
  let htrap := apply_trap (set_icache (set_tlb h tlb) ic) false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys)) in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x2F ->
  decode32 raw = Some (I_SC aw aq rl rd rs1 rs2) ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    (sys_rom sys) (sys_ram sys) txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched tf ->
  Forall scalar_ram_load_store_success txns ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va (atomic_width_to_access aw) = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk (sys_ram sys) (sys_ram sys) ->
  Forall scalar_ram_load_store_success walk ->
  (exc = ExcStorePageFault \/ exc = ExcStoreAccessFault) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    sail_macro_step handle step_no false (fun _ => true) s (board_memory sys) false final (board_memory sys) trace /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.
Proof.
  intros cs priv eff va code htrap sys_final delegated vec Hboundary Hwait Hnone Hop Hdecode
    Hmatch Htrace Hpaging Hsatp Hstatus Hlegal Hmask Halign Htranslation Hwalk Hwalk_trace Hcause
    Hepc Hsd Hnonguest Hvec.
  destruct Hmatch as (Hsource_fetch & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  rewrite Hdecode in Hsource_fetch.
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (sail_insn := ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1,
    width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd)).
  set (exception := match exc with
    | ExcStorePageFault => ST.E_SAMO_Page_Fault tt
    | _ => ST.E_SAMO_Access_Fault tt
    end).
  assert (Hkind : scalar_address_exception exc exception).
  { unfold exception. destruct Hcause as [-> | ->]; constructor. }
  assert (Hdecode_sail : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
    fetched sail_insn fetched []).
  { rewrite (scalar_decoded_sc_sail_decode raw aw aq rl rd rs1 rs2 Hop Hdecode). constructor. }
  assert (Htranslated : translation_active cs eff = true) by (inversion Htranslation; assumption).
  destruct (scalar_exact_board_address_trap_from_fetch_and_walk 0x80000000 sys h s step_no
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
        by (unfold exception; destruct Hcause as [-> | ->]; inversion Hreported; reflexivity);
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
    Hepc Hsd Hnonguest Hvec)
    as (final & trace & _ & Hsail & _ & Hschedule & Hfinal & _).
  exists final, trace. exact (conj Hsail (conj Hschedule Hfinal)).
Qed.

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_sc_aligned_admissible i s mem : Prop :=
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
      let priv := hart_priv h in
      let va := read_xreg h rs1 in
      let w := atomic_width_to_access aw in
      let eff := effective_priv cs priv AccStore in
      (eff = PrivM -> scalar_pmm_disabled s PrivM) /\
      is_aligned va w = true /\
      (forall pa tlb_data walk,
        translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
        bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
          walk (sys_ram sys) (sys_ram sys) ->
        pmp_check (csr_pmp cs) eff pa w AccStore = true ->
        pma_check_access cfg pa w AccStore true false = Some pma_ram_attrs ->
        reservation_matches cfg (hart_reservation h) pa = true ->
        forall addr b, ic !! addr = Some b ->
          bv_unsigned addr < bv_unsigned pa \/
          bv_unsigned pa + width_bytes_Z w <= bv_unsigned addr)).

Theorem scalar_exact_board_sc_aligned_round i sys h s :
  related sys h s ->
  scalar_exact_board_sc_aligned_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (_ & _ & Hactive & Hdispatch & raw & aw & aq & rl & rd & rs1 & rs2 & fetched & tf &
      Hop & Hdecode & Hactual & Hpolicy).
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
  destruct (Hpolicy sys h txns tlb ic Hrelated eq_refl (proj1 Hmatch))
    as (Hmachine & Halign & Houtside).
  set (va := read_xreg h rs1).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccStore).
  assert (Hmask : scalar_pmm_disabled s eff) by exact (Hpmm eff Hmachine).
  destruct (scalar_exact_board_aligned_atomic_source_cases 0x80000000 0 cs tlb priv
    AccStore true va aw (sys_ram sys) ltac:(lia) (or_intror (or_introl (conj eq_refl eq_refl))) Halign)
    as (walk & outcome & Htranslate & Hwalk & Hwalk_trace & Hcase).
  destruct outcome as [pa tlb_data|exc].
  - destruct Hcase as (_ & [Hdeny | (Hallow & Hrange & Hpma)]).
    + set (code := exception_code ExcStoreAccessFault).
      set (htrap := apply_trap (set_icache (set_tlb h tlb_data) ic) false code va).
      set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
      destruct (scalar_exact_board_aligned_sc_protection_trap_from_fetch sys h s (input_step_no i)
        raw aw aq rl rs1 rs2 rd tlb ic pa tlb_data txns walk fetched tf Hop Hdecode
        Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal Hmask
        Halign Htranslate Hwalk Hdeny Hepc Hsd (fun _ => Hnonguest) (Hvec code))
        as (final & trace & _ & Hsail & _ & [[Hschedule _ _] _] & Hfinal).
      exists sys_final, htrap, final, trace. split; [exact Hschedule|]. split; [exact Hsail|].
      split.
      * eapply rt_trans; [exact Hreach|].
        now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
      * split; [|exact Hfinal].
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
        unfold htrap, apply_trap, take_trap. cbn beta zeta.
        destruct (_ && _); exact Hicache.
    + destruct (scalar_exact_board_sc_from_matched_fetch sys h s (input_step_no i)
        raw aw aq rl rd rs1 rs2 tlb ic txns fetched tf pa tlb_data walk
        Hboundary Hwait Hnone Hop Hdecode Hmatch Htrace Hpaging Hsatp Hstatus Hlegal
        Hmask Halign Hrange Hallow Htranslate Hwalk)
        as (final & trace & _ & Hsail & _ & [[Hschedule _ _] _] & Hfinal).
      set (matched := reservation_matches cfg (hart_reservation h) pa).
      set (ram_after := scalar_exact_sc_ram_after aw matched (sys_ram sys) pa (read_xreg h rs2)).
      set (h_final := set_sbuf (retire_to (write_xreg
        (set_reservation (set_icache (set_tlb h tlb_data) ic) None) rd (sail_sc_result_value matched))
        (bv_add_Z (hart_pc h) 4)) []).
      set (sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram_after)).
      exists sys_final, h_final, final, trace. split; [exact Hschedule|]. split; [exact Hsail|].
      split.
      * eapply rt_trans; [exact Hreach|].
        now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
      * split; [|exact Hfinal].
        change (icache_byte_matches_ram ram_after (hart_icache h_final)).
        assert (Hfinal_icache : hart_icache h_final = ic).
        { unfold h_final, retire_to, write_xreg.
          destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
        rewrite Hfinal_icache.
        unfold ram_after, scalar_exact_sc_ram_after.
        destruct matched eqn:Hmatched; [|exact Hicache].
        eapply (ram_store_outside_cache_preserves_coherence
          (vb_ram_base board) (vb_ram_size board) pa (atomic_width_to_access aw)
          (read_xreg h rs2) (sys_ram sys) (Z_to_bv 64 0)).
        -- unfold range_contains in Hrange. apply bool_decide_eq_true_1 in Hrange.
           change (0x80000000 <= bv_unsigned pa /\
             bv_unsigned pa + width_bytes_Z (atomic_width_to_access aw) <= 0x100000000) in Hrange.
           change (bv_unsigned pa + width_bytes_Z (atomic_width_to_access aw) < 18446744073709551616).
           lia.
        -- now apply Ram_Store.
        -- exact (Houtside pa tlb_data walk Htranslate Hwalk Hallow Hpma Hmatched).
        -- exact Hicache.
  - set (code := exception_code exc).
    set (htrap := apply_trap (set_icache (set_tlb h tlb) ic) false code va).
    set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
    destruct (scalar_exact_board_sc_translation_fault_from_fetch sys h s (input_step_no i)
      raw aw aq rl rd rs1 rs2 tlb ic txns fetched tf walk exc
      Hboundary Hwait Hnone Hop Hdecode Hmatch Htrace Hpaging Hsatp Hstatus Hlegal Hmask
      Halign Htranslate Hwalk Hwalk_trace Hcase Hepc Hsd (fun _ => Hnonguest) (Hvec code))
      as (final & trace & Hsail & [[Hschedule _ _] _] & Hfinal).
    exists sys_final, htrap, final, trace. split; [exact Hschedule|]. split; [exact Hsail|].
    split.
    + eapply rt_trans; [exact Hreach|].
      now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
    + split; [|exact Hfinal].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
      unfold htrap, apply_trap, take_trap. cbn beta zeta.
      destruct (_ && _); exact Hicache.
Qed.

End Replay.
