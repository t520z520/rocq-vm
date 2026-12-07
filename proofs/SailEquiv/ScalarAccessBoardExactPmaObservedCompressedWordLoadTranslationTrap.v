(** * Recover a served aligned C.LW translation trap from the typed observation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge IrqEquivUpdateFull
  ScalarAccessPointerMask ScalarAccessCounterGates ScalarAccessBoardControls
  ScalarAccessSourceTranslationDeterminism ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaObservedCompressedTrapFetch ScalarAccessRvcWordMemoryDecode
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaLoadBoardFinishLength
  ScalarAccessBoardExactPmaCompressedLoadReflect ScalarAccessBoardExactPmaLoadTranslationContext
  ScalarAccessBoardExactPmaCompressedWordLoadTranslationTrap.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_aligned_compressed_word_load_translation_route sys h (half : word16) tlb : Prop :=
  let imm := sext64 (bv_zero_extend 12 (rvc_word_memory_offset half)) in
  let va := bv_add (read_xreg h (rvc_reg (bv_extract 7 3 half))) imm in
  let ram := sys_ram sys in
  let cs := hart_csr h in
  let priv := hart_priv h in
  bv_extract 0 2 half = Z_to_bv 2 0 /\
  bv_extract 13 3 half = Z_to_bv 3 2 /\
  is_aligned va W4 = true /\
  exists exc walk,
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransFault exc) /\
    bus_txns_step bus walk ram ram.

Theorem scalar_exact_board_reachable_observed_compressed_word_load_translation_traps `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address
    execution info :
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let eff := effective_priv (hart_csr h) (hart_priv h) AccLoad in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (execution, info))) ->
  ST.instr_info_compressed info = true ->
  (forall half fetch_txns tlb ic,
    ST.instr_info_instbits info = bv_zero_extend 32 half ->
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
    bus_txns_step bus fetch_txns ram ram ->
    scalar_exact_board_aligned_compressed_word_load_translation_route sys h half tlb) ->
  exists half fetch_txns tlb ic walk exc,
    let va := bv_add (read_xreg h (rvc_reg (bv_extract 7 3 half))) (zext64 (rvc_word_memory_offset half)) in
    let htrap := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code exc) va in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    let decoded := I_Load W4 true (rvc_reg (bv_extract 2 3 half)) (rvc_reg (bv_extract 7 3 half))
      (zext64 (rvc_word_memory_offset half)) in
    ST.instr_info_instbits info = bv_zero_extend 32 half /\
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (Some decoded) tlb ic) /\
    HTrap false cause trap_address = HTrap false (exception_code exc) va /\
    translate_addr_direct cfg (hart_csr h) tlb (hart_priv h) AccLoad va walk (TransFault exc) /\
    bus_txns_step bus walk ram ram /\
    hart_tlb htrap = tlb /\ hart_icache htrap = ic /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ walk)) htrap ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final htrap final /\
    waiting = false /\ final_mem = mem /\ scalar_board_controls_preserved s final /\
    (scalar_pmm_disabled s PrivM -> scalar_pmm_disabled final PrivM).
Proof.
  intros ram mem initial eff Hinvariant Hpmm Hmacro Hobserve Htyped Hcompressed Hroute.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address execution info
    Hinvariant Hmacro Hobserve Htyped Hcompressed)
    as (_ & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & _).
  pose proof Hmatch as (Hraw_fetch & Hfetch_bus & _ & _ & Hfetched & Hfetch_cache & Hfetch_frame).
  destruct (Hroute half fetch_txns tlb ic Hbits Hraw_fetch Hfetch_bus)
    as (Hq & Hf & Haligned & known_exc & known_walk & Hknown & Hknown_bus).
  set (imm := bv_zero_extend 12 (rvc_word_memory_offset half)).
  set (va := bv_add (read_xreg h (rvc_reg (bv_extract 7 3 half))) (sext64 imm)).
  assert (Hram : forall walk pa tlb',
    translate_addr_direct cfg (hart_csr h) tlb (hart_priv h) AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram -> 0x80000000 <= bv_unsigned pa).
  { intros walk pa tlb' Htrans Hbus.
    destruct (scalar_source_direct_translation_ram_deterministic
      (vb_ram_base board) (vb_ram_size board) ram cfg (hart_csr h) tlb (hart_priv h)
      AccLoad va known_walk (TransFault known_exc) walk (TransOk pa tlb')
      Hknown Htrans Hknown_bus Hbus) as (_ & Himpossible).
    discriminate Himpossible. }
  destruct (scalar_exact_board_aligned_compressed_word_load_translation_trap_reflects
    initial_ram disk sectors sys h s step_no half tlb ic fetch_txns fetched t_fetch
    waiting final final_mem trace cause trap_address Hinvariant Hq Hf Hmatch Hpmm Haligned Hram
    Hmacro Hobserve)
    as [(exc & exception & reported & walk & t_translate & t_active & Hlabel & Hfetch &
        _ & _ & _ & Htranslate & Hwalk & Htlb & Hic & Hsource & Hwaiting & Hmemory &
        Hclocked & Hexact & Hcontrols & Hfinal_pmm)
      | (outer & inner & executed & t_active & t_fragment & _ & _ & _ & Hphysical)].
  - exists half, fetch_txns, tlb, ic, walk, exc.
    rewrite <- rvc_word_memory_sign_extended_offset.
    refine (conj Hbits (conj Hfetch (conj Hlabel (conj Htranslate (conj Hwalk (conj Htlb
      (conj Hic (conj _ (conj Hclocked (conj Hexact
        (conj Hwaiting (conj Hmemory (conj Hcontrols Hfinal_pmm))))))))))))).
    rewrite Hlabel. exact Hsource.
  - exfalso.
    set (sampled := sample_retirement_state (sail_mip_before_callback s)).
    set (entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2)).
    set (h_read := set_icache (set_tlb h tlb) ic).
    destruct (scalar_exact_board_compressed_data_entry h fetched tlb ic Hfetched Hfetch_cache)
      as (Hentry & Hcache & _ & _).
    pose proof Hinvariant as (Hreach & _ & Hboundary).
    destruct (scalar_exact_board_reachable_data_profile
      initial_ram disk sectors sys h s Hreach Hboundary)
      as (Hpaging & Hsatp & _ & Hlegal & _ & _ & _ & _ & _ & _).
    assert (Hentry_frame : scalar_fetch_data_reg_frame sampled entry).
    { eapply scalar_fetch_data_reg_frame_trans with (s' := fetched).
      - intros r Htlb _. exact (Hfetch_frame r Htlb).
      - apply scalar_fetch_data_reg_frame_nextpc. }
    pose proof (scalar_board_controls_from_sampled_data_frame s entry Hentry_frame)
      as Hcontrol_frame.
    assert (Hentry_controls : scalar_exact_board_sv39_controls 0x80000000 entry).
    { eapply scalar_exact_board_sv39_controls_frame.
      2: exact (scalar_exact_boundary_controls _ _ _ _ Hboundary).
      intros r Hin. apply Hcontrol_frame.
      unfold scalar_exact_board_sv39_control_registers in Hin.
      unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
    destruct (scalar_exact_board_load_translation_fault_context h_read entry (sys_rom sys) ram
      va known_walk known_exc Hentry Hcache Hentry_controls Hpaging Hsatp Hlegal Hknown Hknown_bus)
      as (exception & t_known & _ & Hfailure & _).
    destruct Hphysical as
      (pa & pbmt & translated & t_translate & fault_pa & fault_kind & reads & t_read &
        fault_va & addressed & t_address & t_trap & Hsuccess & _ & _ & _ & _).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hfailure Hsuccess) as (Himpossible & _).
    discriminate Himpossible.
Qed.
