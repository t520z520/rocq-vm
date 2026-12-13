(** * Realize the exact board endpoint from a reflected RAM trap *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  PCBridge ClockBridge HartStateEquiv MemComposition
  EcallEbreakEquiv EcallEbreakEquiv_TrapDispatch IrqEquivTrapBoundary IrqEquivTimerProfile
  SailBoardInputs LrScEquiv ScalarAccessUpdateMip
  ScalarAccessBoardBoundary ScalarAccessBoardControls ScalarAccessBoardCachePostlude
  ScalarAccessBoardBoundaryComposition ScalarAccessDirectTranslationCache
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardReservationProfile ScalarAccessBoardSoftwareMip
  ScalarAccessSourceBoardMacro ScalarAccessBoardPostlude WfiBoundary
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessOrdinaryTrapHandler ScalarAccessOrdinaryTrapState
  ScalarAccessOrdinaryTrapBoardFrame ScalarAccessSupervisorTrap
  ScalarAccessRetiredMacro ScalarAccessTrappedMacro
  ScalarAccessMacroObservation ScalarAccessBoardTrapExcinstOffset FenceEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
From RocqVMProofs.SailEquiv Require Import SailRunDeterminism
  ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaTrapExcinstOffsetFinalizeFocused
  ScalarAccessBoardScalarSetup ScalarAccessUpdateMip IrqEquivUpdateFull IrqEquivSourceMipBridge.

Open Scope Z_scope.

Theorem scalar_exact_board_observed_ram_trap_finish `{FloatOps}
    sys h h_body s s_irq body step_no exc exception va access_va reported info ti tb
    txns waiting final final_mem trace :
  let ram_size := 0x80000000 in
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let ram := sys_ram sys in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let cs := hart_csr h_body in
  let priv := hart_priv h_body in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception va in
  let htrap := apply_trap h_body false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target := if delegated then ST.Supervisor else ST.Machine in
  R_scalar_exact_board_boundary ram_size sys h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0 ->
  scalar_address_exception exc exception ->
  R_hart h_body body ->
  hart_wait h_body = false ->
  R_sail_board_devices sys body ->
  scalar_mip_software_frame cs body ->
  R_scalar_direct_translation_cache (hart_tlb h_body) body ->
  scalar_board_controls_preserved s body ->
  R_sail_reservation (hart_reservation h_body) body ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) (MachineWord.N_to_word 1 1) = true ->
  legalize_epc (hart_pc h_body) = hart_pc h_body ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.Trap (ST.register_lookup sail_priv_reg body, reported, sail_pc body) =
    Sail.with_excinst_offset
      (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body)) access_va ->
  sail_run handle (Sail.run_hart_active step_no) (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Trap (ST.register_lookup sail_priv_reg body, reported, sail_pc body), info))
    (body, mem) tb ->
  Forall scalar_ram_load_store_success txns ->
  hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) bus h ram
    (mkHartMacroObservation (HTrap false code va) txns) htrap ram ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  waiting = false /\ final_mem = mem /\
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false code va) /\
  scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
  R_scalar_exact_board_boundary ram_size sys_final htrap final /\
  scalar_board_controls_preserved s final.
Proof.
  intros ram_size board cfg ram bus handle mem cs priv code ctx htrap sys_final delegated vec target
    Hboundary Hmhartid Hkind Hbody Hwait Hdevices Hsoftware Hcache Hcontrols Hreservation HS
    Hepc Hsd Hmachine Hvec Hirq Hirq_active Hoffset Hactive Hsafe Hsource Hactual.
  assert (Hschedule : clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys_final).
  { eapply (scalar_sail_board_source_macro_realizes_sys_steps ram_size)
      with (observation := mkHartMacroObservation (HTrap false code va) txns).
    - apply scalar_sail_board_ram_trace_routes.
    - exact (scalar_exact_boundary_single_hart _ _ _ _ Hboundary).
    - exact (scalar_exact_boundary_hart0 _ _ _ _ Hboundary).
    - eapply scalar_hart_ram_macro_trace_routable; eassumption.
    - exact Hsource. }
  destruct (scalar_exact_board_ordinary_trap_finalize_excinst_offset_controls
    ram_size sys h h_body s s_irq body step_no exc exception va access_va reported info ti tb
    Hboundary Hmhartid Hkind Hbody Hwait Hdevices Hsoftware Hcache Hcontrols Hreservation HS
    Hepc Hsd Hmachine Hvec Hirq Hirq_active Hoffset Hactive Hschedule)
    as (expected & expected_trace & Hmacro & Houtcome & Hround & Hnext & Hfinal_controls).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hmacro)
    as (Hwaiting & Hfinal & Hmem & Htrace).
  subst waiting final final_mem trace.
  exact (conj eq_refl (conj eq_refl (conj Houtcome (conj Hround (conj Hnext Hfinal_controls))))).
Qed.

(** A translation fault leaves the registers at their post-fetch values. *)
Lemma scalar_exact_board_postfetch_ram_trap_frame sys h s fetched fetched_tlb fetched_icache :
  let s_irq := sail_mip_before_callback s in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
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
  pose proof (scalar_board_data_register_frame s fetched body) as Hlookup.
  assert (Hbody : forall r, r <> sail_tlb_reg -> ST.register_lookup r body =
    ST.register_lookup r (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)))
    by (intros; reflexivity).
  split.
  - rewrite (Hlookup _ Hfetch Hbody) by (reflexivity || discriminate).
    exact (scalar_exact_boundary_mhartid _ _ _ _ Hboundary).
  - split.
    + eapply scalar_fetch_data_preserves_board_devices; [exact Hfetch|exact Hbody|].
      exact (scalar_exact_boundary_devices _ _ _ _ Hboundary).
    + split.
      * apply (scalar_software_mip_frame_congr (hart_csr h) _ s_irq body);
          [reflexivity|reflexivity| |exact Hsoftware].
        unfold sail_mip_raw, body, put_sail_nextpc.
        rewrite register_lookup_set_other by reflexivity.
        rewrite Hfetch by discriminate.
        now rewrite sample_retirement_lookup_other by reflexivity.
      * split.
        -- exact (scalar_board_controls_through_translation s fetched body Hfetch Hbody).
        -- split.
           ++ unfold R_sail_reservation.
              rewrite (Hlookup _ Hfetch Hbody) by (reflexivity || discriminate).
              exact (scalar_exact_boundary_reservation _ _ _ _ Hboundary).
           ++ change (@eq_vec 1 (Sail._get_Misa_S
                (ST.register_lookup (ST.R_bitvector_64 ST.misa) body))
                (MachineWord.N_to_word 1 1) = true).
              rewrite (Hlookup _ Hfetch Hbody) by (reflexivity || discriminate).
              fold sail_r_misa.
              rewrite (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary).
              reflexivity.
Qed.
