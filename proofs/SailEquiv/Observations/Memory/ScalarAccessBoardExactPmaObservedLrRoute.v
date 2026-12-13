(** * Derive a served aligned LR route from actual retirement *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv IrqEquivUpdateFull IrqEquivTimerProfile
  MacroSchedule BoundaryOutcomeAgreement SeqMacroOutcome ICacheBoundary ScalarAccessPointerMask ScalarAccessBoardControls
  ScalarAccessBoardTranslationProfile ScalarAccessOrdinaryTrapHandler ScalarAccessLrScRawDecode
  ScalarPagingProfilePreservation ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro
  ScalarAccessSourceRamTrace ScalarAccessBoardSourceTranslationFault
  ScalarAccessAtomicNoncanonicalFault Sv39EquivAtomicPermission
  ScalarAccessBoardExactPmaWalkAddressTrap ScalarAccessBoardExactPmaLrWalkedFault
  ScalarAccessBoardExactPmaAtomicTranslationFault ScalarAccessBoardExactPmaAtomicSourceCases
  ScalarAccessBoardExactPmaLr ScalarAccessBoardExactPmaLrProtectionTrap LrScEquiv StoreBuffer
  ScalarAccessBoardExactPmaObservedLr ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Lemma scalar_exact_board_actual_retirement_excludes_trap
    step_no s mem waiting final final_mem trace wait_trap regs_trap mem_trap trace_trap async code addr :
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  sail_macro_step handle step_no false (fun _ => true) s mem wait_trap regs_trap mem_trap trace_trap ->
  sail_macro_observes_hart_outcome handle step_no false s mem wait_trap trace_trap (HTrap async code addr) ->
  False.
Proof.
  intros Ha Hretired Hb Htrap.
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb)
    as (Hwait & _ & _ & Htrace).
  rewrite Hwait, Htrace in Hretired.
  pose proof (sail_macro_hart_outcome_unique handle step_no false (fun _ => true)
    s mem wait_trap regs_trap mem_trap trace_trap HRetired (HTrap async code addr) Hb Hretired Htrap) as Hbad.
  discriminate Hbad.
Qed.

Theorem scalar_exact_board_reachable_observed_aligned_lr_route `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info aw aq rl rd rs1 :
  let ram := sys_ram sys in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let raw := ST.instr_info_instbits info in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  bv_extract 0 7 raw = Z_to_bv 7 0x2F ->
  decode32 raw = Some (I_LR aw aq rl rd rs1) ->
  is_aligned (read_xreg h rs1) (atomic_width_to_access aw) = true ->
  hart_wait h = false /\
  exists fetch_txns fetch_tlb ic fetched t_fetch,
    scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
      (sys_rom sys) ram fetch_txns (FetchOk 4 raw (decode32 raw) fetch_tlb ic)
      (ST.F_Base raw) fetch_tlb fetched t_fetch /\
    Forall scalar_ram_load_store_success fetch_txns /\
    scalar_exact_board_served_lr_route sys h aw rs1 fetch_tlb.

Proof.
  intros ram initial raw (Hinvariant & Hmachine) Hactual Hretired Htyped
    Hcompressed Hop Hdecode Halign.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info raw
    Hinvariant Hactual Hretired Htyped Hcompressed eq_refl)
    as (Hwait & txns & tlb & ic & fetched & tf & Hmatch & Hsafe).
  split; [exact Hwait|].
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final
    final_mem trace Hboundary Hwait Hactual Hretired) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hnonguest & Hvec & Hpmm).
  pose proof Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  set (va := read_xreg h rs1).
  set (w := atomic_width_to_access aw).
  set (eff := effective_priv (hart_csr h) (hart_priv h) AccLoad).
  pose proof (Hpmm eff (fun _ => Hmachine)) as Hmask.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  destruct (scalar_exact_board_aligned_atomic_source_cases 0x80000000 0 (hart_csr h) tlb
    (hart_priv h) AccLoad true va aw (sys_ram sys) Hsize (or_introl (conj eq_refl eq_refl)) Halign)
    as (walk & outcome & Htranslate & Hwalk & Hwalk_trace & Hcases).
  destruct outcome as [pa tlb_data|exc].
  - destruct Hcases as (_ & [Hdenied|(Hpmp & Hrange & _)]).
    + set (code := exception_code ExcLoadAccessFault).
      destruct (scalar_exact_board_aligned_lr_protection_trap_from_fetch sys h s step_no
        raw aw aq rl rs1 rd tlb ic pa tlb_data txns walk fetched tf
        Hop Hdecode Hboundary Hwait Hnone Hsafe Hmatch Hpaging Hsatp Hstatus Hlegal Hmask
        Halign Htranslate Hwalk Hdenied Hepc Hsd (fun _ => Hnonguest) (Hvec code))
        as (trapped & trap_trace & _ & Hrun & Htrap & _ & _).
      exfalso.
      eapply scalar_exact_board_actual_retirement_excludes_trap;
        [exact Hactual | exact Hretired | exact Hrun | exact Htrap].
    + exists txns, tlb, ic, fetched, tf.
      split; [exact Hmatch|]. split; [exact Hsafe|].
      split; [exact Halign|].
      exists walk, pa, tlb_data. exact (conj Htranslate (conj Hwalk (conj Hrange Hpmp))).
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
    destruct (scalar_exact_board_address_trap_from_fetch_and_walk 0x80000000 sys h s step_no
      raw txns walk tlb ic (I_LR aw aq rl rd rs1) sail_insn va exc exception
      Hboundary Hwait Hnone
      ltac:(split; [exact Hsource|]; split; [exact Hbus|];
        exists fetched, tf, []; exact (conj Hfetch (conj Hdecode_sail (conj Hcache Hframe))))
      Hwalk ltac:(apply Forall_app; exact (conj Hsafe Hwalk_trace))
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
      as (trapped & trap_trace & _ & Hrun & Htrap & _ & _ & _).
    exfalso.
    eapply scalar_exact_board_actual_retirement_excludes_trap;
      [exact Hactual | exact Hretired | exact Hrun | exact Htrap].
Qed.
