(** * Reflect an observed FSW or FSD translation trap at the exact board boundary *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv FenceEquiv PCBridge ClockBridge
  SailIrqUpdate IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessUpdateMip SailBoardInputs
  IrqEquivActive IrqEquivSourceMipBridge LrScEquiv SigEquiv ScalarAccessBoardBoundary
  ScalarAccessSampledNoIrq ScalarAccessPointerMask ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetch
  ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardCachePostlude
  ScalarAccessFetchDataFrame
  ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardControls ScalarAccessBoardTraceRegisterFrame
  ScalarAccessBoardSoftwareMip
  ScalarAccessBoardTranslationProfile ScalarAccessBoardExactPmaFpAlignedStoreFaultReflect
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding RamChunks BoundaryOutcomeAgreement SeqMacroOutcome
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaObservedRamTrapFinish ScalarAccessSourceFpStoreFault
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessOrdinaryTrapHandler.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.
Import ListNotations.

Lemma scalar_exact_board_postfetch_ram_trap_frame_at length sys h s fetched fetched_tlb fetched_icache :
  let s_irq := sail_mip_before_callback s in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) length) in
  let postfetch := set_icache (set_tlb h fetched_tlb) fetched_icache in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state s_irq)) ->
  scalar_mip_software_frame (hart_csr h) s_irq ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0 /\
  R_sail_board_devices sys body /\
  scalar_mip_software_frame (hart_csr postfetch) body /\
  scalar_board_controls_preserved s body /\
  R_sail_reservation (hart_reservation postfetch) body /\
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
    (MachineWord.N_to_word 1 1) = true.
Proof.
  intros s_irq body postfetch Hboundary Hfetch Hsoftware.
  assert (Hlookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r SailIrqUpdate.r_mip = false ->
    ST.register_lookup r body = ST.register_lookup r s).
  { intros r Htlb Hnext Hretire Hmip. unfold body, put_sail_nextpc.
    rewrite register_lookup_set_other by exact Hnext.
    rewrite Hfetch by exact Htlb.
    rewrite sample_retirement_lookup_other by exact Hretire.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  split.
  - rewrite (Hlookup _) by (reflexivity || discriminate).
    exact (scalar_exact_boundary_mhartid _ _ _ _ Hboundary).
  - split.
    + destruct (scalar_exact_boundary_devices _ _ _ _ Hboundary) as [[Hmsip Hcmp Htime] Hsignals].
      constructor.
      * constructor; rewrite (Hlookup _) by (reflexivity || discriminate); assumption.
      * unfold R_sail_sig in *. now rewrite !(Hlookup _) by (reflexivity || discriminate).
    + split.
      * apply (scalar_software_mip_frame_congr (hart_csr h) _ s_irq body);
          [reflexivity|reflexivity| |exact Hsoftware].
        unfold sail_mip_raw, body, put_sail_nextpc.
        rewrite register_lookup_set_other by reflexivity.
        rewrite Hfetch by discriminate.
        now rewrite sample_retirement_lookup_other by reflexivity.
      * split.
        -- intros r Hin. unfold scalar_board_control_registers in Hin.
           repeat destruct Hin as [<-|Hin]; try contradiction;
             apply Hlookup; reflexivity || discriminate.
        -- split.
           ++ unfold R_sail_reservation.
              rewrite (Hlookup _) by (reflexivity || discriminate).
              exact (scalar_exact_boundary_reservation _ _ _ _ Hboundary).
           ++ change (@eq_vec 1 (Sail._get_Misa_S
                (ST.register_lookup (ST.R_bitvector_64 ST.misa) body))
                (MachineWord.N_to_word 1 1) = true).
              rewrite (Hlookup _) by (reflexivity || discriminate).
              fold sail_r_misa.
              rewrite (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary).
              reflexivity.
Qed.

Theorem scalar_exact_board_observed_fp_aligned_store_translation_trap_from_active_at `{FloatOps}
    sys h s step_no raw length decoded fetch_result fmt rs src (imm : bv 12)
    tlb1 ic1 fetch_txns fetched t_fetch walk exc exception reported info t_active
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
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let s_irq := sail_mip_before_callback s in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) length) in
  let postfetch := set_icache (set_tlb h tlb1) ic1 in
  let code := exception_code exc in
  let trapped := apply_trap postfetch false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram) in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  decoded = Some (I_FStore fmt rs src (sext64 imm)) ->
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state s_irq)
    rom ram fetch_txns (FetchOk length raw decoded tlb1 ic1) fetch_result tlb1 fetched t_fetch ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w
    (word_to_le_bytes w (read_freg h src)) walk (StoreFault exc va [] tlb1) ->
  translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransFault exc) ->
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
  intros board cfg irqs mtime rom ram handle mem bus cs priv w va s_irq entry
    postfetch code trapped sys_final delegated vec Hdecode Hfp Hboundary Hwait Hnone
    Hmatched Hstore Htranslate Hwalk Hkind Hoffset Hactive Hepc Hsd Hmachine Hvec Hactual.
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
  rewrite Hdecode in Hsource_fetch.
  assert (Hpostfetch_buf : hart_sbuf postfetch = []).
  { change (hart_sbuf h = []). exact Hempty. }
  assert (Htrap_buf : hart_sbuf trapped = []).
  { unfold trapped, apply_trap, take_trap. cbn beta zeta.
    destruct (_ && _)%bool; exact Hpostfetch_buf. }
  pose proof (IrqEquivActive.set_sbuf_nil_of_empty postfetch Hpostfetch_buf) as Hpostfetch_clean.
  assert (Hsource : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation (HTrap false code va) (fetch_txns ++ walk)) trapped ram).
  { pose proof (scalar_source_fp_store_fault_from_served_data_at cfg irqs mtime bus h ram ram ram ram
      fmt rs src (sext64 imm) raw length tlb1 ic1 tlb1 [] fetch_txns walk exc va Hwait Hnone Hempty Hfp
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
  pose proof (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb1 priv AccStore
    va walk exc ram ltac:(lia) Htranslate Hwalk) as Hsafe_walk.
  assert (Hsafe : Forall scalar_ram_load_store_success (fetch_txns ++ walk)).
  { apply Forall_app. now split. }
  assert (Hentry_cache : R_scalar_direct_translation_cache tlb1 entry).
  { apply (scalar_direct_cache_lookup_frame tlb1 fetched); [|exact Hcache].
    unfold entry, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  destruct (scalar_fetch_data_hart_frame_at length h s_irq fetched entry tlb1 ic1 Hirq_rel Hfetch_frame
    (fun r _ => eq_refl)) as (_ & _ & Hpostfetch & _ & _).
  destruct (scalar_exact_board_postfetch_ram_trap_frame_at length sys h s fetched tlb1 ic1 Hboundary Hfetch_frame
    (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask))
    as (Hmhartid & Hdevices & Hsoftware & Hcontrols & Hreserve & HS_body).
  split; [exact Hsource|].
  exact (scalar_exact_board_observed_ram_trap_finish sys h postfetch s s_irq entry step_no exc
    exception va (ST.Virtaddr va) reported info t_update t_active (fetch_txns ++ walk)
    waiting final final_mem trace Hboundary Hmhartid Hkind Hpostfetch Hwait Hdevices Hsoftware
    Hentry_cache Hcontrols Hreserve HS_body Hepc Hsd Hmachine Hvec Hupdate
    (R_hart_active h s_irq Hirq_rel Hwait) Hoffset Hactive Hsafe Hsource Hactual).
Qed.

Theorem scalar_exact_board_observed_fp_aligned_store_translation_trap_from_active `{FloatOps}
    sys h s step_no raw fmt
    tlb1 ic1 fetch_txns fetched t_fetch walk exc exception reported info t_active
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
  let rs := bv_extract 15 5 raw in
  let src := bv_extract 20 5 raw in
  let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let s_irq := sail_mip_before_callback s in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let postfetch := set_icache (set_tlb h tlb1) ic1 in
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
  store_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w
    (word_to_le_bytes w (read_freg h src)) walk (StoreFault exc va [] tlb1) ->
  translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransFault exc) ->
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
  intros board cfg irqs mtime rom ram handle mem bus cs priv w rs src imm va s_irq entry
    postfetch code trapped sys_final delegated vec Hopcode Hwidth.
  exact (scalar_exact_board_observed_fp_aligned_store_translation_trap_from_active_at
    sys h s step_no raw 4 (decode32 raw) (ST.F_Base raw) fmt rs src imm
    tlb1 ic1 fetch_txns fetched t_fetch walk exc exception reported info t_active
    waiting final final_mem trace (scalar_decode_raw_fp_store raw fmt Hopcode Hwidth)).
Qed.
