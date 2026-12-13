(** * Reflect an observed FSW or FSD translation trap at the exact board boundary *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv FenceEquiv PCBridge ClockBridge
  SailIrqUpdate IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessUpdateMip SailBoardInputs
  IrqEquivActive
  ScalarAccessSampledNoIrq ScalarAccessPointerMask ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetch
  ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardCachePostlude
  ScalarAccessAlignedLoadFrameMacro
  ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardControls ScalarAccessBoardTraceRegisterFrame
  ScalarAccessBoardSoftwareMip
  ScalarAccessBoardTranslationProfile ScalarAccessBoardExactPmaFpAlignedStoreFaultReflect
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding RamChunks BoundaryOutcomeAgreement SeqMacroOutcome
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaObservedRamTrapFinish ScalarAccessSourceFpStoreFault
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessDirectTranslationCache.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.
Import ListNotations.

Theorem scalar_exact_board_observed_fp_translated_sig_version_store_width_fault_from_active `{FloatOps}
    sys h s step_no raw fmt
    tlb1 ic1 fetch_txns fetched t_fetch walk tlb2 exception reported info t_active
    waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let w := scalar_fp_access_width fmt in
  let pa := scalar_board_sig_version_write_pa_focused in
  let rs := bv_extract 15 5 raw in
  let src := bv_extract 20 5 raw in
  let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let s_irq := sail_mip_before_callback s in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let postfetch := set_icache (set_tlb h tlb2) ic1 in
  let exc := ExcStoreAccessFault in
  let code := exception_code exc in
  let trapped := apply_trap postfetch false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram) in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  bv_extract 0 7 raw = Z_to_bv 7 0x27 ->
  bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state s_irq)
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch ->
  R_scalar_direct_translation_cache tlb2 entry ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w
    (word_to_le_bytes w (read_freg h src)) walk (StoreFault exc va [] tlb2) ->
  translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransOk pa tlb2) ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa w AccStore = false ->
  bus_txns_step bus walk ram ram ->
  scalar_address_exception exc exception ->
  ST.Trap (ST.register_lookup sail_priv_reg entry, reported, sail_pc entry) =
    Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg entry,
      scalar_address_exception_context exception va, sail_pc entry)) (ST.Virtaddr va) ->
  sail_run handle (Sail.run_hart_active step_no) (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Trap (ST.register_lookup sail_priv_reg entry, reported, sail_pc entry), info))
    (entry, mem) t_active ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation (HTrap false code va) (fetch_txns ++ walk)) trapped ram /\
  waiting = false /\ final_mem = mem /\
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false code va) /\
  scalar_board_clocked_macro_execution board step_no sys h s sys_final trapped final /\
  R_scalar_exact_board_boundary 0x80000000 sys_final trapped final /\
  scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv w pa rs src imm va s_irq entry
    postfetch exc code trapped sys_final delegated vec Hopcode Hwidth Hfp Hboundary Hwait Hnone
    Hmatched Hentry_cache Hstore Htranslate Hpmp Hwalk Hkind Hoffset Hactive Hepc Hsd Hmachine Hvec Hactual.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa; reflexivity).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hrel.
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem Hrel HS
    (scalar_exact_boundary_devices _ _ _ _ Hboundary)
    (scalar_exact_boundary_software_mip _ _ _ _ Hboundary))
    as (t_update & Hupdate & Hirq_rel & Hmip & Hmask).
  destruct Hmatched as (Hsource_fetch & Hfetch_bus & _ & _ & Hfetched & Hcache & Hfetch_frame).
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hfetch_bus)
    as Hsafe_fetch.
  rewrite (scalar_decode_raw_fp_store raw fmt Hopcode Hwidth) in Hsource_fetch.
  assert (Hpostfetch_buf : hart_sbuf postfetch = []).
  { change (hart_sbuf h = []). exact Hempty. }
  assert (Htrap_buf : hart_sbuf trapped = []).
  { unfold trapped, apply_trap, take_trap. cbn beta zeta.
    destruct (_ && _)%bool; exact Hpostfetch_buf. }
  pose proof (IrqEquivActive.set_sbuf_nil_of_empty postfetch Hpostfetch_buf) as Hpostfetch_clean.
  assert (Hsource : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation (HTrap false code va) (fetch_txns ++ walk)) trapped ram).
  { pose proof (scalar_source_fp_store_fault_from_served_data cfg irqs mtime bus h ram ram ram ram
      fmt rs src (sext64 imm) raw tlb1 ic1 tlb2 [] fetch_txns walk exc va Hwait Hnone Hempty Hfp
      Hsource_fetch Hstore Hfetch_bus Hwalk) as Hsource.
    change (bus_txns_step bus (scalar_drain_txns (hart_sbuf
        (apply_trap (set_sbuf postfetch []) false code va))) ram ram ->
      hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
        (mkHartMacroObservation (HTrap false code va)
          ((fetch_txns ++ walk) ++ scalar_drain_txns
            (hart_sbuf (apply_trap (set_sbuf postfetch []) false code va))))
        (set_sbuf (apply_trap (set_sbuf postfetch []) false code va) []) ram) in Hsource.
    rewrite Hpostfetch_clean in Hsource.
    change (bus_txns_step bus (scalar_drain_txns (hart_sbuf trapped)) ram ram ->
      hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
        (mkHartMacroObservation (HTrap false code va)
          ((fetch_txns ++ walk) ++ scalar_drain_txns (hart_sbuf trapped)))
        (set_sbuf trapped []) ram) in Hsource.
    rewrite Htrap_buf, app_nil_r in Hsource.
    assert (Hdrain : bus_txns_step bus (scalar_drain_txns []) ram ram) by constructor.
    specialize (Hsource Hdrain).
    replace (set_sbuf trapped []) with trapped in Hsource; [exact Hsource|].
    clear - Htrap_buf. destruct trapped; cbn in *; subst; reflexivity. }
  assert (Hsafe_walk : Forall scalar_ram_load_store_success walk).
  { exact (scalar_direct_success_translation_load_store_trace cfg cs tlb1 priv AccStore
      va walk pa tlb2 Htranslate). }
  assert (Hsafe : Forall scalar_ram_load_store_success (fetch_txns ++ walk)).
  { apply Forall_app. now split. }
  destruct (scalar_fetch_data_hart_frame h s_irq fetched entry tlb2 ic1 Hirq_rel Hfetch_frame
    (fun r _ => eq_refl)) as (_ & _ & Hpostfetch & _ & _).
  destruct (scalar_exact_board_postfetch_ram_trap_frame sys h s fetched tlb2 ic1 Hboundary Hfetch_frame
    (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask))
    as (Hmhartid & Hdevices & Hsoftware & Hcontrols & Hreserve & HS_body).
  split; [exact Hsource|].
  exact (scalar_exact_board_observed_ram_trap_finish sys h postfetch s s_irq entry step_no exc
    exception va (ST.Virtaddr va) reported info t_update t_active (fetch_txns ++ walk)
    waiting final final_mem trace Hboundary Hmhartid Hkind Hpostfetch Hwait Hdevices Hsoftware
    Hentry_cache Hcontrols Hreserve HS_body Hepc Hsd Hmachine Hvec Hupdate
    (R_hart_active h s_irq Hirq_rel Hwait) Hoffset Hactive Hsafe Hsource Hactual).
Qed.
