(** * Exact-PMA faulting base bodies that perform no data access *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge FenceEquiv MachineRegisterEquiv
  SeqMacro SeqMacroOutcome BoundaryOutcomeAgreement RamChunks
  IrqEquivTimerProfile ScalarAccessUpdateMip ScalarAccessSampledNoIrq
  IrqEquivUpdateFull SailIrqUpdate MacroSchedule SailBoardInputs ClintEquiv_Profile SigEquiv
  IrqEquivSourceMipBridge IrqEquivTrapBoundary PrivEquiv_MretSretMacro
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls
  ScalarAccessBoardSoftwareMip ScalarAccessBoardCachePostlude ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardFetchFaultMacro
  ScalarAccessSupervisorTrap EcallEbreakEquiv ScalarAccessOrdinaryTrapHandler ScalarAccessOrdinaryTrapState ScalarAccessOrdinaryTrapBoardFrame.
From RocqVMProofs.SailEquiv Require Import MemComposition EcallEbreakEquiv_TrapDispatch
  IrqEquivActive ActiveOpImm ScalarAccessActiveLoad ScalarAccessRetiredMacro ScalarAccessMacroObservation
  ScalarAccessFetchDataFrame ScalarAccessCounterGates ScalarAccessPointerMask ScalarAccessPaging StoreBuffer
  SatpModePreservation ScalarPagingProfilePreservation ScalarMstatusModePreservation
  ScalarAccessAmoMisaligned ScalarAccessBoardPagedAmoExecute AmoEquivRam PmpEquiv
  LrScEquiv ScalarAccessTrappedMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaAlignedLoadPmpTrap ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardAmoMisaligned ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardDispatchAmoMisaligned ScalarAccessBoardPagedAmoExecute
  ScalarAccessAmoEncoding ScalarAccessAmoSailDecode ScalarAccessSourceRamTrace MacroSchedule
  ICacheBoundary ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardInitialBare
  ScalarAccessBoardClockSchedule.
Import ListNotations.
Open Scope Z_scope.

(** Apply the data-side trap proof with the TLB installed by fetch. *)
Theorem scalar_exact_board_address_trap_from_fetch_with_cache `{FloatOps}
    ram_size sys h s step_no (raw : word32) txns tlb' ic
    (source_insn : Instr) (sail_insn : ST.instruction) fva exc exception :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception fva in
  let outcome := HTrap false code fva in
  let delegated := (negb (bool_decide (priv = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb') ic in
  let htrap := apply_trap h_read false code fva in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched t_fetch t_decode,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched t_decode /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  scalar_address_exception exc exception ->
  (forall body, R_hart h_read body ->
    scalar_board_controls_preserved s body ->
    R_scalar_direct_translation_cache tlb' body ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true ->
    exists execute_trace,
      sail_run handle (Sail.execute sail_insn)
        (body, mem) (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body))
        (body, mem) execute_trace) ->
  (fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun result event => (result, event)) cfg irqs mtime h (outcome, HBus txns) htrap) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome txns) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary ram_size sys_final htrap final.
Proof.
  intros board cfg irqs mtime ram rom s_irq sampled handle mem bus cs priv
    code ctx outcome delegated vec h_read htrap sys_final
    Hboundary Hwait Hnone Hfetch_op Htrace_success Hkind Hexec_op Hsource_step
    HEPC Hsd Hmachine Hvec.
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hhart0.
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hbuffer.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hrel.
  pose proof (scalar_exact_boundary_devices _ _ _ _ Hboundary) as Hdev.
  pose proof (scalar_exact_boundary_cache _ _ _ _ Hboundary) as Hcache.
  pose proof (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) as Hsoftware.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { rewrite (scalar_exact_board_boundary_misa sys h s ram_size Hboundary). reflexivity. }
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).
  destruct Hfetch_op
    as (Hsource & Hbus & fetched & tf & tdecode & Hfetch & Hdecode_registers & Hfetched_cache & Hframe).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hdecode_registers) as Hdecode.
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched body tlb' ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & _ & Hbody_frame).
  assert (Hbody_lookup : forall r, r <> sail_tlb_reg -> r <> sail_nextpc_reg ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r body = ST.register_lookup r s).
  { intros r Htlb Hnext Hinc Hnot_mip. rewrite Hbody_frame by assumption.
    unfold s_irq. rewrite sample_retirement_lookup_other by exact Hinc.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hbody_cache : R_scalar_direct_translation_cache tlb' body).
  { apply (scalar_direct_cache_lookup_frame tlb' fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
  { now rewrite Hbody_lookup by (reflexivity || discriminate). }
  pose proof (scalar_board_controls_through_translation s fetched body Hframe
    ltac:(intros; reflexivity)) as Hbody_controls.
  destruct (Hexec_op body Hbody Hbody_controls Hbody_cache HS_body) as (texecute & Hexec).
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_base handle
    ltac:(intros T e [regs memory]; reflexivity) ltac:(intros; reflexivity)
    ltac:(intros; reflexivity)
    sampled mem fetched mem fetched mem body mem step_no raw sail_insn
    false td [] tf tdecode _ (outcome := ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body))
    Hdispatch Hreenter Hfetch Hdecode Hlanding I Hexec)
    as (tb & Hactive).
  assert (Hsource_macro : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation outcome txns) htrap ram).
  { assert (Htrap_empty : hart_sbuf htrap = []).
    { unfold htrap. rewrite hart_sbuf_apply_trap. exact Hbuffer. }
    rewrite <- (set_sbuf_nil_of_empty htrap Htrap_empty) at 1.
    replace txns with (txns ++ map drain_txn (hart_sbuf htrap)) at 1
      by now rewrite Htrap_empty, app_nil_r.
    eapply LabeledMacro with (event := HBus txns) (h1 := htrap) (b1 := ram).
    - exact Hbuffer.
    - apply LabeledBoundaryBus.
      exact (Hsource_step Hsource).
    - exact Hbus.
    - rewrite Htrap_empty. constructor. }
  assert (Hrequests : scalar_ram_macro_requests board txns).
  { exact (scalar_successful_ram_transactions_routable board txns ram ram Htrace_success Hbus). }
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys_final).
  { exact (scalar_sail_board_source_macro_realizes_sys_steps ram_size
      (scalar_sail_board_ram_trace_routes _) sys h htrap (mkHartMacroObservation outcome txns) ram
      Hsingle Hhart0 Hrequests Hsource_macro). }
  assert (Hbody_dev : R_sail_board_devices sys body).
  { destruct Hdev as [[Hmsip Hcmp Htime] Hsig]. constructor.
    - constructor; rewrite Hbody_lookup by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !Hbody_lookup by (reflexivity || discriminate). }
  assert (Hbody_mip : scalar_mip_software_frame (hart_csr h_read) body).
  { apply (scalar_software_mip_frame_congr cs _ s_irq body); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw. rewrite Hbody_frame by discriminate.
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hbody_res : R_sail_reservation (hart_reservation h_read) body).
  { unfold R_sail_reservation. rewrite Hbody_lookup by (reflexivity || discriminate).
    exact (scalar_exact_boundary_reservation _ _ _ _ Hboundary). }
  assert (Hbody_hartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0).
  { rewrite Hbody_lookup by (reflexivity || discriminate).
    exact (scalar_exact_boundary_mhartid _ _ _ _ Hboundary). }
  destruct (scalar_exact_board_ordinary_trap_finalize_from_active ram_size sys h h_read s s_irq body
    step_no exc exception fva _ ti tb Hboundary Hbody_hartid
    Hkind Hbody Hwait Hbody_dev Hbody_mip Hbody_cache Hbody_controls Hbody_res HS_body
    HEPC Hsd Hmachine Hvec Hirq (R_hart_active h s_irq Hirq_rel Hwait) Hactive Hschedule)
    as (final & trace & Hsail & Hobs & Hexecution & Hfinal).
  exists final, trace. exact (conj Hsource_macro (conj Hsail (conj Hobs (conj Hexecution Hfinal)))).
Qed.

(** Use the same trap composition when execution does not need the TLB relation. *)
Theorem scalar_exact_board_address_trap_from_fetch `{FloatOps}
    ram_size sys h s step_no (raw : word32) txns tlb' ic
    (source_insn : Instr) (sail_insn : ST.instruction) fva exc exception :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception fva in
  let outcome := HTrap false code fva in
  let delegated := (negb (bool_decide (priv = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb') ic in
  let htrap := apply_trap h_read false code fva in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched t_fetch t_decode,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched t_decode /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  scalar_address_exception exc exception ->
  (forall body, R_hart h_read body ->
    scalar_board_controls_preserved s body ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true ->
    exists execute_trace,
      sail_run handle (Sail.execute sail_insn)
        (body, mem) (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body))
        (body, mem) execute_trace) ->
  (fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun result event => (result, event)) cfg irqs mtime h (outcome, HBus txns) htrap) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome txns) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary ram_size sys_final htrap final.
Proof.
  cbv zeta.
  intros Hboundary Hwait Hnone Hfetch Htrace Hexception Hexecute Hsource Hepc Hsd Hnonguest Hvec.
  eapply scalar_exact_board_address_trap_from_fetch_with_cache;
    [exact Hboundary|exact Hwait|exact Hnone|exact Hfetch|exact Htrace|exact Hexception| |
     exact Hsource|exact Hepc|exact Hsd|exact Hnonguest|exact Hvec].
  intros body Hbody Hcontrols _ HS.
  exact (Hexecute body Hbody Hcontrols HS).
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_misaligned_amo_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    forall sys h, related sys h s -> mem = board_memory sys ->
      scalar_base_misaligned_amo_encoding h s raw).

Theorem scalar_exact_board_misaligned_amo_round i sys h s :
  related sys h s ->
  scalar_exact_board_misaligned_amo_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated (_ & _ & Hactive & Hdispatch & raw & fetched & tf & Hactual & Hpolicy).
  pose proof (Hpolicy sys h Hrelated eq_refl) as Hencoding.
  destruct Hrelated as (Hreach & Hcoherent & Hboundary).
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
  destruct Hencoding as [aw op aq rl rd rs1 rs2 Hraw Hdecode Halign Hpmm_machine].
  rewrite Hdecode in Hsource_fetch.
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccAMO).
  assert (Hpmm_initial : scalar_pmm_disabled s eff).
  { exact (Hpmm eff Hpmm_machine). }
  set (fva := read_xreg h rs1).
  set (raw_source := I_AMO aw op aq rl rd rs1 rs2).
  set (sail_insn := ST.AMO (sail_amoop_of_vm op, aq, rl, ST.Regidx rs2, ST.Regidx rs1,
    width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd)).
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (htrap := apply_trap h_read false (exception_code ExcStoreAccessFault) fva).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  assert (Hexec : forall body, R_hart h_read body ->
      scalar_board_controls_preserved s body ->
      @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true ->
      exists execute_trace,
        sail_run (sail_scalar_physical_effects board) (Sail.execute sail_insn)
          (body, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
          (ST.Trap (ST.register_lookup sail_priv_reg body,
            scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fva, sail_pc body))
          (body, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) execute_trace).
  { intros body Hbody Hcontrols HS_body.
    assert (Hpmm_body : scalar_pmm_disabled body eff).
    { exact (scalar_board_controls_frame_pmm s body eff Hcontrols Hpmm_initial). }
    pose proof (scalar_paging_registers_from_hart h_read body eff Hbody Hpaging Hsatp) as Hprofile.
    destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
    set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
    destruct (sail_board_amo_setup_from_profile board h_read body
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) (sail_amoop_of_vm op) aq rl rs1 aw
      (rh_xregs _ _ Hbody) (R_mc_mstatus _ _ (rh_machine_csrs _ _ Hbody))
      (rh_privilege _ _ Hbody) Hmpv Hmpp HS_body Hpmm_body Hprofile)
      as (tinfo & taddr & tpriv & Hinfo & Haddr & Hpriv_read).
    assert (Hnoguest : Sail.access_is_gva ai = false).
    { unfold ai, Sail.access_is_gva. cbn beta iota zeta. destruct eff; reflexivity. }
    destruct (scalar_sail_board_execute_amo_misaligned board body
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) op aq rl rs1 rs2 rd aw ai fva
      tinfo taddr Halign Hnoguest Hinfo Haddr) as (tp & tfault & Hexecute).
    eexists. exact Hexecute. }
  pose proof (scalar_source_amo_misaligned_direct (board_to_platform_cfg board 0)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) h txns 4 raw tlb ic
    aw op aq rl rd rs1 rs2 Hwait Hnone) as Hsource.
  assert (Hdecode_sail : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
    fetched sail_insn fetched []).
  { unfold sail_insn. rewrite Hraw, sail_decode_amo_symbolic. destruct aw; constructor. }
  destruct (scalar_exact_board_address_trap_from_fetch 0x80000000 sys h s (input_step_no i)
    raw txns tlb ic raw_source sail_insn fva ExcStoreAccessFault (ST.E_SAMO_Access_Fault tt)
    Hboundary Hwait Hnone
    ltac:(exact (conj Hsource_fetch (conj Hbus
      (ex_intro _ fetched (ex_intro _ tf (ex_intro _ []
        (conj Hfetch (conj Hdecode_sail (conj Hcache Hframe)))))))))
    Htrace ScalarAccessStore Hexec (fun Hfetch_source => Hsource Hfetch_source Halign)
    Hepc Hsd (fun _ => Hnonguest) (Hvec (exception_code ExcStoreAccessFault)))
    as (final & trace & _ & Hsail & _ & [[Hschedule _ _] _] & Hfinal).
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
