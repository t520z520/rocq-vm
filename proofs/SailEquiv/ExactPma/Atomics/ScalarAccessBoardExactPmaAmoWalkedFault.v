(** * Exact-PMA replay of structural page-walk faults for AMO.W and AMO.D *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed ClockBridge PCBridge
  HartStateEquiv MachineRegisterEquiv PmpEquiv IrqEquivTimerProfile XRegBridge
  IrqEquivUpdateFull MacroSchedule ICacheBoundary ScalarAccessPointerMask
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessOrdinaryTrapHandler
  ScalarAccessLrScRawDecode ScalarAccessLrSetup ScalarAccessLrPmlen ScalarAccessVirtualRead
  ScalarAccessPaging ScalarAccessBareTranslation ScalarAccessBoardAtomicGeometry
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessPmaRangeComposition ScalarAccessBoardLrScMisaligned
  ScalarAccessAtomicVirtualTranslationFault ScalarAccessAtomicExecuteFault
  ScalarAccessAtomicNoncanonicalFault Sv39EquivCanonical Sv39EquivAtomicPermission Sv39EquivWalkBody
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaEarlyAddressTrap ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import MemComposition ScalarAccessAddressing
  Sv39EquivTlbHitFault Sv39EquivWalkRun ScalarAccessDirectTranslationCache
  ScalarAccessAtomicStructuralWalkFault ScalarAccessBoardExactPmaWalkAddressTrap
  ScalarAccessSourceRamTrace ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardExactPmaTranslation ScalarAccessSourceFaultWalk
  ScalarAccessSourceWalk ScalarAccessFetchExceptionContext ScalarAccessLrScMisaligned.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaLrWalkedFault
  AmoEquivRam ScalarAccessBoardAmoSetup ScalarAccessAmoEncoding ScalarAccessAmoSailDecode.
From RocqVMProofs.SailEquiv Require SailBareTranslate SailPostlude.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

Local Lemma scalar_amo_pmlen_register_run s priv sop aq rl :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s priv ->
  exists tr, sail_run (with_registers reject_effects)
      (Sail.get_pmlen (sail_amo_access sop aq rl) (pmp_sail_priv priv)) s 0 s tr.
Proof.
  intros HS Hmode.
  rewrite sail_amo_get_pmlen_eq.
  set (access := ST.Store ST.Data).
  assert (Happlicable : exists flag tr, sail_run (with_registers reject_effects)
      (Sail.is_pmm_applicable access (pmp_sail_priv priv)) s flag s tr).
  { destruct priv; unfold Sail.is_pmm_applicable; cbn [pmp_sail_priv].
    - do 2 eexists. eapply SailRunNext; [reflexivity|constructor].
    - do 2 eexists. eapply SailRunNext; [reflexivity|constructor].
    - rewrite SailBareTranslate.bind_return. do 2 eexists. constructor. }
  destruct Happlicable as (flag & ta & Hflag).
  destruct (ScalarAccessPointerMask.sail_scalar_pmm_disabled_runs s priv HS Hmode) as [tp Hpmm].
  destruct (sail_scalar_pmlen_zero (with_registers reject_effects) priv access s flag ta Hflag
    (fun _ => ex_intro _ tp Hpmm)) as [t Hlength].
  now exists t.
Qed.

Local Lemma scalar_amo_access_info_register_run s cs priv sop aq rl pmlen_trace :
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = pmp_sail_priv priv ->
  Sail._get_Mstatus_MPV (csr_mstatus cs) = Z_to_bv 1 0 ->
  (bv_bit (csr_mstatus cs) mstatus_MPRV_bit = true ->
    exists p, priv_of_bv (bv_extract 11 2 (csr_mstatus cs)) = Some p) ->
  sail_run (with_registers reject_effects)
    (Sail.get_pmlen (sail_amo_access sop aq rl)
      (pmp_sail_priv (effective_priv cs priv AccAMO)))
    s 0 s pmlen_trace ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.default_access_info (sail_amo_access sop aq rl))
    s
    {| ST.AccessInfo_eff_privilege := pmp_sail_priv (effective_priv cs priv AccAMO);
       ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
    s trace.
Proof.
  intros Hstatus Hcurrent Hmpv Hmpp Hmask.
  eexists. unfold Sail.default_access_info.
  econstructor; [reflexivity |]. econstructor; [reflexivity |].
  cbn beta iota zeta. rewrite Hstatus, Hcurrent.
  pose proof (sail_scalar_effective_privilege cs priv true Hmpv Hmpp) as Heff.
  cbv zeta in Heff.
  rewrite sail_effective_privilege_amo_is_store.
  rewrite Heff, MemComposition.bind_return.
  eapply sail_run_bind; [exact Hmask | constructor].
Qed.

Theorem sail_board_amo_translation_fault_body_projected board h s mem aw op aq rl rs1 rs2 rd exception ttranslate walk :
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccAMO in
  let va := read_xreg h rs1 in
  let sop := sail_amoop_of_vm op in
  let ctx := scalar_address_exception_context exception va in
  let result := ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s) in
  R_hart h s ->
  scalar_paging_registers cs eff s ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  scalar_pmm_disabled s eff ->
  is_aligned va (atomic_width_to_access aw) = true ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (sail_amo_access sop aq rl) (pmp_sail_priv eff))
    (s, mem) (Values.Err (ctx, tt)) (s, mem) ttranslate ->
  ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttranslate = walk ->
  exists trace, sail_run handle
    (Sail.execute (ST.AMO (sop, aq, rl, ST.Regidx rs2, ST.Regidx rs1,
      width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd)))
    (s, mem) result (s, mem) trace /\
  ptw_read_txns (vb_ram_base board) (vb_ram_size board) trace = walk.
Proof.
  intros handle cs priv eff va sop ctx result Hrel Hpaging Hstatus HS Hpmm Halign Htranslate Htrace.
  destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  destruct (scalar_amo_pmlen_register_run s eff sop aq rl HS Hpmm) as (tpmlen & Hpmlen).
  destruct (scalar_amo_access_info_register_run s cs priv sop aq rl tpmlen
    (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)) (R_hart_privilege _ _ Hrel)
    Hmpv Hmpp Hpmlen) as (ti & Hinfo).
  destruct (sail_scalar_satp_mode_agrees reject_effects cs eff s Hpaging) as (tmode & Hmode).
  destruct (ScalarAccessBoardExactPmaLrWalkedFault.scalar_lr_transformed_address_register_run
    h s rs1 (Z_to_bv 12 0) (sail_amo_access sop aq rl) ai (atomic_width_to_access aw)
    eff _ tmode (R_hart_xregs _ _ Hrel) eq_refl eq_refl Hmode) as (ta & Haddr).
  assert (Hzero : bv_add va (sext64 (Z_to_bv 12 0)) = va).
  { change (@add_vec_int 64 va 0 = va). apply ScalarAccessVirtualRead.add_addr_zero. }
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Haddr) as Haddr_phys.
  change (sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64)
      (sail_amo_access sop aq rl) ai (width_bytes_Z (atomic_width_to_access aw)))
    (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add va (sext64 (Z_to_bv 12 0))))) (s, mem) ta)
    in Haddr_phys.
  rewrite Hzero in Haddr_phys.
  assert (Hcur : exists tp,
    sail_run (with_registers reject_effects) (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) s
      (pmp_sail_priv priv) s tp).
  { eexists. eapply SailRunNext with (v := pmp_sail_priv priv) (s1 := s).
    - change (Some (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s, s) =
        Some (pmp_sail_priv priv, s)). now rewrite (R_hart_privilege _ _ Hrel).
    - constructor. }
  destruct Hcur as (tp & Hcur).
  assert (Htrap : exists ttrap, sail_run (with_registers reject_effects) (Sail.trap ctx) s result s ttrap).
  { unfold Sail.trap, result, sail_priv_reg, sail_pc.
    eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap as (ttrap & Htrap).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hinfo) as Hinfo_phys.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hcur) as Hcur_phys.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Htrap) as Htrap_phys.
  destruct (sail_aligned_atomic_virtual_geometry va aw Halign) as [Haligned _].
  exists (ti ++ ta ++ tp ++ ttranslate ++ ttrap). split.
  - exact (sail_execute_amo_from_translation_fault handle ltac:(intros T err [regs ram']; reflexivity)
      op aw aq rl rs1 rs2 rd (ST.Virtaddr va) ai (pmp_sail_priv priv) ctx result
      (s, mem) (s, mem) (s, mem) (s, mem) (s, mem)
      ti ta tp ttranslate ttrap Haligned Hinfo_phys Haddr_phys Hcur_phys Htranslate Htrap_phys).
  - rewrite !ptw_read_txns_app.
    assert (Hregisters : forall A (m : ST.M A) x tr,
        sail_run (with_registers reject_effects) m s x s tr ->
        ptw_read_txns (vb_ram_base board) (vb_ram_size board) tr = []).
    { intros A m x tr Hrun.
      exact (proj2 (Sv39EquivTlbHitFault.sv39_hit_register_run
        (vb_ram_base board) (vb_ram_size board) (sail_main_ram mem) A m s x tr Hrun)). }
    now rewrite (Hregisters _ _ _ _ Hinfo), (Hregisters _ _ _ _ Haddr),
      (Hregisters _ _ _ _ Hcur), (Hregisters _ _ _ _ Htrap), Htrace, app_nil_r.
Qed.

Theorem sail_board_amo_structural_fault_body_from_profile board h s rom ram aw op aq rl rs1 rs2 rd walk fault :
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccAMO in
  let va := read_xreg h rs1 in
  let mem := mkSailPhysicalMemory rom ram in
  let sop := sail_amoop_of_vm op in
  let ctx := scalar_address_exception_context (scalar_atomic_structural_walk_exception_type AccAMO fault) va in
  let result := ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s) in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  scalar_pmm_disabled s eff ->
  (pmp_sail_priv eff = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  is_aligned va (atomic_width_to_access aw) = true ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  tlb_direct_lookup (hart_tlb h) (satp_asid (csr_satp cs)) va = None ->
  sv39_fault_walk_reads (board_to_platform_cfg board 0) cs (vb_ram_base board) (vb_ram_size board)
    va s ram 2 (Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs))) walk fault ->
  exists trace, sail_run handle
    (Sail.execute (ST.AMO (sop, aq, rl, ST.Regidx rs2, ST.Regidx rs1,
      width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd)))
    (s, mem) result (s, mem) trace /\
  ptw_read_txns (vb_ram_base board) (vb_ram_size board) trace = walk.
Proof.
  intros handle cs priv eff va mem sop ctx result Hrel Hcache Hprofile Hsatp Hstatus HS Hpmm Hukte
    Hsse Hpbmt Halign Hactive Hcanonical Hlookup Hwalk.
  pose proof (scalar_paging_registers_from_hart h s eff Hrel Hprofile Hsatp) as Hpaging.
  assert (Hnotmachine : eff <> PrivM).
  { intro Hmachine. unfold translation_active in Hactive. now rewrite Hmachine in Hactive. }
  assert (Hpriv : sv39_permission_priv eff (pmp_sail_priv eff))
    by (destruct eff; [constructor | constructor | contradiction]).
  destruct (Hpaging Hnotmachine) as (_ & Hmisa & Hsxl & _).
  destruct (scalar_sv39_atomic_structural_fault_from_direct_translation_cache board
    (board_to_platform_cfg board 0) h s rom ram AccAMO va (sail_amo_access sop aq rl)
    (pmp_sail_priv eff) walk fault Hrel Hcache Hactive Hcanonical Hpriv (Sv39AtomicPermAMO sop aq rl)
    Hmisa Hsxl Hukte Hsse Hpbmt Hlookup Hwalk) as (_ & _ & ttranslate & Htranslate & Htrace).
  exact (sail_board_amo_translation_fault_body_projected board h s mem aw op aq rl rs1 rs2 rd
    (scalar_atomic_structural_walk_exception_type AccAMO fault) ttranslate walk
    Hrel Hpaging Hstatus HS Hpmm Halign Htranslate Htrace).
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context {H : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_amo_structural_walk_fault_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists aw op aq rl rd rs1 rs2 fetched trace,
    let raw := scalar_amo_word aw op aq rl rs1 rs2 rd in
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    forall sys h txns tlb ic,
      related sys h s -> mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccAMO in
      let va := read_xreg h rs1 in
      is_aligned va (atomic_width_to_access aw) = true /\
      translation_active cs eff = true /\
      sv39_va_canonical va = true /\
      tlb_direct_lookup tlb (satp_asid (csr_satp cs)) va = None /\
      exists walk fault,
        translate_addr_direct cfg cs tlb (hart_priv h) AccAMO va walk
          (TransFault (sv39_walk_exception AccAMO fault)) /\
        bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
          walk (sys_ram sys) (sys_ram sys) /\
        forall body,
          R_hart (set_icache (set_tlb h tlb) ic) body ->
          scalar_exact_board_sv39_controls 0x80000000 body ->
          sv39_fault_walk_reads cfg cs (vb_ram_base board) (vb_ram_size board) va body (sys_ram sys)
            2 (Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs))) walk fault).

Theorem scalar_exact_board_amo_structural_walk_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_amo_structural_walk_fault_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (_ & _ & Hactive & Hdispatch & aw & op & aq & rl & rd & rs1 & rs2 & fetched & tf & Hactual & Hpolicy).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  assert (Hwait : hart_wait h = false)
    by exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Hpc & Hepc & Hsd & Hnonguest & Hvec & Hpmm).
  set (raw := scalar_amo_word aw op aq rl rs1 rs2 rd) in *.
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched tf
    Hboundary Hpaging Hsatp Hlegal Hcoherent Hpc Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & Hicache).
  destruct Hmatch as (Hsource_fetch & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  destruct (Hpolicy sys h txns tlb ic Hrelated eq_refl Hsource_fetch)
    as (Halign & Htranslated & Hcanonical & Hlookup & walk & fault & Htranslation & Hwalk & Hpaired).
  unfold raw in Hsource_fetch. rewrite scalar_amo_decode in Hsource_fetch.
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (sail_insn := ST.AMO (sail_amoop_of_vm op, aq, rl, ST.Regidx rs2, ST.Regidx rs1,
    width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd)).
  set (va := read_xreg h rs1).
  set (exc := sv39_walk_exception AccAMO fault).
  set (exception := scalar_atomic_structural_walk_exception_type AccAMO fault).
  set (code := exception_code exc).
  set (htrap := apply_trap h_read false code va).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  assert (Hdecode_sail : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
    fetched sail_insn fetched []).
  { unfold sail_insn, raw. rewrite sail_decode_amo_symbolic. destruct aw; constructor. }
  assert (Hmask : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccAMO)).
  { apply Hpmm. intro Hmachine.
    unfold translation_active in Htranslated. now rewrite Hmachine in Htranslated. }
  assert (Hwalk_trace : Forall scalar_ram_load_store_success walk).
  { exact (scalar_sail_board_fault_translation_trace_success 0x80000000 0 (hart_csr h) tlb
      (hart_priv h) AccAMO va walk exc (sys_ram sys) ltac:(lia) Htranslation Hwalk). }
  destruct (scalar_exact_board_address_trap_from_fetch_and_walk 0x80000000 sys h s (input_step_no i)
    raw txns walk tlb ic (I_AMO aw op aq rl rd rs1 rs2) sail_insn va exc exception
    Hboundary Hwait Hnone
    ltac:(split; [exact Hsource_fetch|]; split; [exact Hbus|];
      exists fetched, tf, []; exact (conj Hfetch (conj Hdecode_sail (conj Hcache Hframe))))
    Hwalk ltac:(apply Forall_app; exact (conj Htrace Hwalk_trace))
    (scalar_atomic_structural_walk_exception_agrees AccAMO fault)
    ltac:(intros body Hbody Hcontrols Hbody_cache HS;
      assert (Hexact_controls : scalar_exact_board_sv39_controls 0x80000000 body);
      [eapply scalar_exact_board_sv39_controls_frame;
        [|exact (scalar_exact_boundary_controls _ _ _ _ Hboundary)];
        intros r Hr; apply Hcontrols; unfold scalar_exact_board_sv39_control_registers in Hr;
        unfold scalar_board_control_registers; cbn [In] in Hr |- *; tauto|];
      pose proof (Hpaired body Hbody Hexact_controls) as Hstructural;
      destruct Hexact_controls as [_ _ Hukte Hsse Hpbmt];
      exact (sail_board_amo_structural_fault_body_from_profile board h_read body (sys_rom sys) (sys_ram sys)
        aw op aq rl rs1 rs2 rd walk fault Hbody Hbody_cache Hpaging Hsatp Hstatus HS
        (scalar_board_controls_frame_pmm s body _ Hcontrols Hmask)
        (fun _ => Hukte) Hsse Hpbmt Halign Htranslated Hcanonical Hlookup Hstructural))
    ltac:(intros Hfetch_source;
      exact (scalar_source_atomic_translation_fault_with_walk cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) h (I_AMO aw op aq rl rd rs1 rs2) aw rs1 AccAMO false txns walk 4 raw tlb ic exc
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
