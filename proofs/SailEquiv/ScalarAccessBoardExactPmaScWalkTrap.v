(** * Trace-preserving SC.W/D translation faults under the exact PMA board *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailPhysicalBusEmbed ClockBridge PCBridge
  HartStateEquiv MachineRegisterEquiv PmpEquiv IrqEquivTimerProfile XRegBridge
  IrqEquivUpdateFull MacroSchedule ICacheBoundary ScalarAccessPointerMask
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessOrdinaryTrapHandler
  ScalarAccessLrScRawDecode ScalarAccessScSetup ScalarAccessVirtualRead
  ScalarAccessBoardScVmemWrite SailPostlude ScalarAccessExecuteStore
  ScalarAccessPaging ScalarAccessBareTranslation ScalarAccessBoardAtomicGeometry
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessPmaRangeComposition ScalarAccessBoardLrScMisaligned ScalarAccessLrScMisaligned
  ScalarAccessAtomicVirtualTranslationFault ScalarAccessAtomicExecuteFault
  ScalarAccessAtomicStructuralWalkFault ScalarAccessAtomicNoncanonicalFault
  ScalarAccessAmoExecute ScalarAccessAddressing MemComposition SailBareTranslate
  Sv39EquivTlbHitFault Sv39EquivWalkRun Sv39EquivWalkBody Sv39EquivAtomicPermission
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaWalkAddressTrap
  ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaScTrap
  ScalarAccessBoardExactPmaLrWalkedFault
  ScalarAccessDirectTranslationCache ScalarAccessSourceRamTrace ScalarAccessBoardSourceTranslationFault.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

Local Lemma scalar_sc_pmlen_register_run s eff aq rl :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.get_pmlen (ST.StoreConditional (aq, rl, ST.Data)) (pmp_sail_priv eff))
    s 0 s trace.
Proof.
  intros HS Hpmm. rewrite sail_sc_get_pmlen_eq.
  set (access := ST.Store ST.Data).
  assert (Happlicable : exists flag tr, sail_run (with_registers reject_effects)
    (Sail.is_pmm_applicable access (pmp_sail_priv eff)) s flag s tr).
  { destruct eff; unfold Sail.is_pmm_applicable; cbn [pmp_sail_priv].
    - do 2 eexists. eapply SailRunNext; [reflexivity|constructor].
    - do 2 eexists. eapply SailRunNext; [reflexivity|constructor].
    - rewrite SailBareTranslate.bind_return. do 2 eexists. constructor. }
  destruct Happlicable as (flag & ta & Hflag).
  destruct (ScalarAccessPointerMask.sail_scalar_pmm_disabled_runs s eff HS Hpmm) as [tp Hmode].
  exact (sail_scalar_pmlen_zero (with_registers reject_effects) eff access s flag ta Hflag
    (fun _ => ex_intro _ tp Hmode)).
Qed.

Local Lemma scalar_sc_sv39_setup_register_runs h s aw aq rl rs1 :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  R_hart h s ->
  scalar_paging_registers cs eff s ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  translation_active cs eff = true ->
  exists ti ta tp,
    sail_run (with_registers reject_effects) (Sail.default_access_info kind) s ai s ti /\
    sail_run (with_registers reject_effects)
      (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) kind ai
        (width_bytes_Z (atomic_width_to_access aw)))
      s (ST.Ext_DataAddr_OK (ST.Virtaddr (read_xreg h rs1))) s ta /\
    sail_run (with_registers reject_effects) (Sail.is_vmem_active (pmp_sail_priv eff))
      s true s tp.
Proof.
  intros cs priv eff kind ai Hrel Hpaging Hstatus HS Hmask Hactive.
  destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)) as Hstatus_reg.
  assert (Hcur : ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = pmp_sail_priv priv)
    by exact (R_hart_privilege _ _ Hrel).
  destruct (scalar_sc_pmlen_register_run s eff aq rl HS Hmask) as (tpmlen & Hpmlen).
  destruct (sail_scalar_satp_mode_agrees reject_effects cs eff s Hpaging) as (tmode & Hmode).
  rewrite Hactive in Hmode.
  assert (Hinfo : exists ti, sail_run (with_registers reject_effects)
    (Sail.default_access_info kind) s ai s ti).
  { eexists. unfold Sail.default_access_info.
    econstructor; [reflexivity |]. econstructor; [reflexivity |].
    cbn beta iota zeta. rewrite Hstatus_reg, Hcur.
    pose proof (sail_scalar_effective_privilege cs priv true Hmpv Hmpp) as Heff.
    cbv zeta in Heff. unfold kind. rewrite sail_effective_privilege_sc_is_store.
    lazymatch goal with
    | |- context[Sail.effectivePrivilege (ST.Store ST.Data) ?status ?current] =>
        replace (Sail.effectivePrivilege (ST.Store ST.Data) status current)
          with (ST.returnM (pmp_sail_priv eff)) by (symmetry; exact Heff)
    end.
    rewrite MemComposition.bind_return.
    eapply sail_run_bind; [exact Hpmlen | constructor]. }
  destruct Hinfo as (ti & Hinfo).
  destruct (ScalarAccessBoardExactPmaLrWalkedFault.scalar_lr_transformed_address_register_run
    h s rs1 (Z_to_bv 12 0) kind ai (atomic_width_to_access aw) eff ST.Sv39 tmode
    (R_hart_xregs _ _ Hrel) eq_refl eq_refl Hmode) as [ta Haddr].
  assert (Hzero : bv_add (read_xreg h rs1) (sext64 (Z_to_bv 12 0)) = read_xreg h rs1).
  { change (@add_vec_int 64 (read_xreg h rs1) 0 = read_xreg h rs1).
    apply ScalarAccessVirtualRead.add_addr_zero. }
  change (sail_run (with_registers reject_effects)
    (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) kind ai
      (width_bytes_Z (atomic_width_to_access aw)))
    s (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add (read_xreg h rs1) (sext64 (Z_to_bv 12 0))))) s ta)
    in Haddr.
  rewrite Hzero in Haddr.
  exists ti, ta, tmode. split; [exact Hinfo|]. split; [exact Haddr|].
  exact (sail_scalar_virtual_memory_active (with_registers reject_effects) eff true s tmode Hmode).
Qed.

Local Lemma scalar_sc_embed_register_trace board rom ram A (m : ST.M A) s value trace :
  sail_run (with_registers reject_effects) m s value s trace ->
  sail_run (sail_scalar_physical_effects board) m
    (s, mkSailPhysicalMemory rom ram) value (s, mkSailPhysicalMemory rom ram) trace /\
  ptw_read_txns (vb_ram_base board) (vb_ram_size board) trace = [].
Proof.
  intro Hrun. split.
  - now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - exact (proj2 (Sv39EquivTlbHitFault.sv39_hit_register_run
      (vb_ram_base board) (vb_ram_size board) ram _ _ _ _ _ Hrun)).
Qed.

Theorem sail_board_sc_sv39_translation_fault_with_walk board h s rom ram aw aq rl rs1 rs2 rd
    exception ttranslation walk :
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let va := read_xreg h rs1 in
  let w := atomic_width_to_access aw in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  let mem := mkSailPhysicalMemory rom ram in
  let ctx := scalar_address_exception_context exception va in
  let result := ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s) in
  R_hart h s ->
  scalar_paging_registers cs eff s ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  translation_active cs eff = true ->
  is_aligned va w = true ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) kind (pmp_sail_priv eff))
    (s, mem) (Values.Err (ctx, tt)) (s, mem) ttranslation ->
  ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttranslation = walk ->
  exists trace,
    sail_run handle
      (Sail.execute (ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w, ST.Regidx rd)))
      (s, mem) result (s, mem) trace /\
    ptw_read_txns (vb_ram_base board) (vb_ram_size board) trace = walk.
Proof.
  intros handle cs eff va w kind mem ctx result Hrel Hpaging Hstatus HS Hmask Hactive
    Halign Htranslate Htranslation_trace.
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  destruct (scalar_sc_sv39_setup_register_runs h s aw aq rl rs1
    Hrel Hpaging Hstatus HS Hmask Hactive)
    as (ti & ta & tpaging & Hinfo_reg & Haddr_reg & Hpaging_reg).
  destruct (scalar_sc_embed_register_trace board rom ram _ _ _ _ _ Hinfo_reg) as (Hinfo & Hti).
  destruct (scalar_sc_embed_register_trace board rom ram _ _ _ _ _ Haddr_reg) as (Haddr & Hta).
  destruct (scalar_sc_embed_register_trace board rom ram _ _ _ _ _ Hpaging_reg) as (Hpage & Htpaging).
  assert (Hcur : exists tp, sail_run (with_registers reject_effects)
    (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) s
    (ST.register_lookup sail_priv_reg s) s tp).
  { eexists. eapply SailRunNext with (s1 := s); [reflexivity|constructor]. }
  destruct Hcur as (tp & Hpriv_reg).
  destruct (scalar_sc_embed_register_trace board rom ram _ _ _ _ _ Hpriv_reg) as (Hpriv & Htp).
  assert (Htrap : exists ttrap, sail_run (with_registers reject_effects) (Sail.trap ctx) s result s ttrap).
  { unfold Sail.trap, result, sail_priv_reg, sail_pc.
    eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap as (ttrap & Htrap_reg).
  destruct (scalar_sc_embed_register_trace board rom ram _ _ _ _ _ Htrap_reg) as (Htrap & Httrap).
  destruct (sail_aligned_atomic_virtual_geometry va aw Halign) as [Haligned Hsplit].
  set (data := scalar_store_payload w (read_xreg h rs2)).
  pose proof (sail_translate_and_write_value_fault handle (ST.Virtaddr va) (width_bytes_Z w)
    data kind ai (aq && rl) rl true ctx
    (s, mem) (s, mem) (s, mem) result ttranslation ttrap Htranslate Htrap) as Hwrite.
  destruct (sail_vmem_write_addr_aligned_sc handle ltac:(intros T e [regs ram']; reflexivity)
    (ST.Virtaddr va) w ai aq rl data
    (s, mem) (s, mem) (ST.register_lookup sail_priv_reg s) true
    (width_bytes_Z w) 0 tp tpaging _ Hpriv
    ltac:(unfold Sail.match_memory_trigger_before; rewrite sail_sdtrig_disabled; reflexivity)
    Haligned Hsplit Hpage Hwrite) as (tm & Hvirtual & Htm).
  pose proof (sail_vmem_write_sc_misaligned handle ltac:(intros T e [regs ram']; reflexivity)
    (ST.Regidx rs1) (Sail.zeros' 64) w aq rl (ST.Virtaddr va) ai data
    (s, mem) (s, mem) (s, mem) result ti ta tm Hinfo Haddr Hvirtual) as Hvmem.
  assert (Hoffset : Sail.with_excinst_offset result (ST.Virtaddr va) = result).
  { exact (scalar_address_trap_offset_at_base exception va
      (ST.register_lookup sail_priv_reg s) (sail_pc s)). }
  rewrite Hoffset in Hvmem.
  destruct (sail_rX_bits_runs reject_effects s rs2) as [tx Hread_reg].
  pose proof (R_hart_xregs h s Hrel rs2) as Hsrc. rewrite <- Hsrc in Hread_reg.
  destruct (scalar_sc_embed_register_trace board rom ram _ _ _ _ _ Hread_reg) as (Hread & Htx).
  exists (tx ++ (ti ++ ta ++ tm) ++ [])%list. split.
  - change (sail_run handle
      (Sail.execute_STORECON aq rl (ST.Regidx rs2) (ST.Regidx rs1) (width_bytes_Z w) (ST.Regidx rd))
      (s, mem) result (s, mem) (tx ++ (ti ++ ta ++ tm) ++ [])).
    unfold Sail.execute_STORECON.
    assert (Hwidth : Z.leb (width_bytes_Z w) Sail.xlen_bytes = true) by (destruct aw; reflexivity).
    rewrite Hwidth, ScalarAccessAmoExecute.scalar_amo_assert_true.
    cbn [ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm].
    eapply sail_run_bind; [exact Hread|]. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hvmem|constructor].
  - rewrite Htm, !ptw_read_txns_app, Htx, Hti, Hta, Htp, Htpaging, Htranslation_trace, Httrap.
    cbn [ptw_read_txns flat_map app].
    now repeat rewrite app_nil_r.
Qed.

Theorem sail_board_sc_structural_walk_fault_body board h s rom ram aw aq rl rs1 rs2 rd walk fault :
  let handle := sail_scalar_physical_effects board in
  let cfg := board_to_platform_cfg board 0 in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let va := read_xreg h rs1 in
  let mem := mkSailPhysicalMemory rom ram in
  let exception := scalar_atomic_structural_walk_exception_type AccStore fault in
  let ctx := scalar_address_exception_context exception va in
  let result := ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s) in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  scalar_pmm_disabled s eff ->
  scalar_exact_board_sv39_controls (vb_ram_size board) s ->
  is_aligned va (atomic_width_to_access aw) = true ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  tlb_direct_lookup (hart_tlb h) (satp_asid (csr_satp cs)) va = None ->
  sv39_fault_walk_reads cfg cs (vb_ram_base board) (vb_ram_size board) va s ram
    2 (Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs))) walk fault ->
  exists trace, sail_run handle
    (Sail.execute (ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1,
      width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd)))
    (s, mem) result (s, mem) trace /\
    ptw_read_txns (vb_ram_base board) (vb_ram_size board) trace = walk.
Proof.
  intros handle cfg cs eff va mem exception ctx result Hrel Hcache Hprofile Hsatp Hstatus HS Hmask
    [_ _ Hukte Hsse Hpbmt] Halign Hactive Hcanon Hlookup Hwalk.
  pose proof (scalar_paging_registers_from_hart h s eff Hrel Hprofile Hsatp) as Hpaging.
  assert (Hnonmachine : eff <> PrivM).
  { intros Hmachine. unfold translation_active in Hactive. now rewrite Hmachine in Hactive. }
  assert (Hpriv : sv39_permission_priv eff (pmp_sail_priv eff))
    by (destruct eff; [constructor | constructor | contradiction]).
  destruct (Hpaging Hnonmachine) as (_ & _ & Hsxl & _).
  destruct (scalar_sv39_atomic_structural_fault_from_direct_translation_cache board cfg h s rom ram
    AccStore va (ST.StoreConditional (aq, rl, ST.Data)) (pmp_sail_priv eff) walk fault
    Hrel Hcache Hactive Hcanon Hpriv (Sv39AtomicPermSC aq rl) HS Hsxl
    (fun _ => Hukte) Hsse Hpbmt Hlookup Hwalk)
    as (_ & _ & ttranslation & Htranslated & Htrace).
  exact (sail_board_sc_sv39_translation_fault_with_walk board h s rom ram aw aq rl rs1 rs2 rd
    exception ttranslation walk Hrel Hpaging Hstatus HS Hmask Hactive Halign Htranslated Htrace).
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context {H : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_sc_structural_walk_fault_admissible i s mem : Prop :=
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
      let eff := effective_priv cs (hart_priv h) AccStore in
      let va := read_xreg h rs1 in
      is_aligned va (atomic_width_to_access aw) = true /\
      translation_active cs eff = true /\
      sv39_va_canonical va = true /\
      tlb_direct_lookup tlb (satp_asid (csr_satp cs)) va = None /\
      exists walk fault,
        translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk
          (TransFault (sv39_walk_exception AccStore fault)) /\
        bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
          walk (sys_ram sys) (sys_ram sys) /\
        (forall body, R_hart (set_icache (set_tlb h tlb) ic) body ->
          scalar_exact_board_sv39_controls 0x80000000 body ->
          sv39_fault_walk_reads cfg cs (vb_ram_base board) (vb_ram_size board) va body
            (sys_ram sys) 2 (Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs))) walk fault)).

Theorem scalar_exact_board_sc_structural_walk_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_sc_structural_walk_fault_admissible i s (board_memory sys) ->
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
    as (Halign & Htranslated & Hcanonical & Hlookup & walk & fault & Htranslation & Hwalk & Hstructural).
  rewrite Hdecode in Hsource_fetch.
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (sail_insn := ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1,
    width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd)).
  set (va := read_xreg h rs1).
  set (exc := sv39_walk_exception AccStore fault).
  set (exception := scalar_atomic_structural_walk_exception_type AccStore fault).
  set (code := exception_code exc).
  set (htrap := apply_trap h_read false code va).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  assert (Hdecode_sail : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
    fetched sail_insn fetched []).
  { rewrite (scalar_decoded_sc_sail_decode raw aw aq rl rd rs1 rs2 Hop Hdecode). constructor. }
  assert (Hmask : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccStore)).
  { apply Hpmm. intro Hmachine. unfold translation_active in Htranslated.
    now rewrite Hmachine in Htranslated. }
  assert (Hwalk_success : Forall scalar_ram_load_store_success walk).
  { exact (scalar_sail_board_fault_translation_trace_success 0x80000000 0 (hart_csr h) tlb
      (hart_priv h) AccStore va walk exc (sys_ram sys) ltac:(lia) Htranslation Hwalk). }
  assert (Htrace_success : Forall scalar_ram_load_store_success (txns ++ walk)).
  { exact (proj2 (@Forall_app BusTxn scalar_ram_load_store_success txns walk)
      (conj Htrace Hwalk_success)). }
  destruct (scalar_exact_board_address_trap_from_fetch_and_walk 0x80000000 sys h s (input_step_no i)
    raw txns walk tlb ic (I_SC aw aq rl rd rs1 rs2) sail_insn va exc exception
    Hboundary Hwait Hnone
    ltac:(split; [exact Hsource_fetch|]; split; [exact Hbus|];
      exists fetched, tf, []; exact (conj Hfetch (conj Hdecode_sail (conj Hcache Hframe))))
    Hwalk Htrace_success (scalar_atomic_structural_walk_exception_agrees AccStore fault)
    ltac:(intros body Hbody Hcontrols Hbody_cache HS;
      assert (Hexact_controls : scalar_exact_board_sv39_controls 0x80000000 body);
      [eapply scalar_exact_board_sv39_controls_frame;
        [|exact (scalar_exact_boundary_controls _ _ _ _ Hboundary)];
        intros r Hr; apply Hcontrols; unfold scalar_exact_board_sv39_control_registers in Hr;
        unfold scalar_board_control_registers; cbn [In] in Hr |- *; tauto|];
      exact (sail_board_sc_structural_walk_fault_body board h_read body (sys_rom sys) (sys_ram sys)
        aw aq rl rs1 rs2 rd walk fault Hbody Hbody_cache Hpaging Hsatp Hstatus HS
        (scalar_board_controls_frame_pmm s body _ Hcontrols Hmask) Hexact_controls
        Halign Htranslated Hcanonical Hlookup (Hstructural body Hbody Hexact_controls)))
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
