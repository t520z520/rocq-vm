(** * Reflect actual base byte and halfword CLINT STORE faults *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailScalarPhysicalBus SailPhysicalBus HartStateEquiv MachineRegisterEquiv ClintEquiv_Profile
  PCBridge ClockBridge FenceEquiv XRegBridge TryStepSuccess IrqEquivUpdateFull IrqEquivTimerProfile JumpAlignment
  ScalarAccessUpdateMip ScalarAccessDirectTranslationCache ScalarAccessFetchDataFrame ScalarAccessCounterGates ScalarAccessBoardTranslationProfile
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessPointerMask PmpEquiv Sv39EquivPmpScan BoardMmioTrace ScalarAccessBoardCachePostlude
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaLoadBoardFinishLength ScalarAccessBoardExactPmaCompressedLoadReflect
  ScalarAccessActiveBaseInversion MemComposition
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPmaClintNarrowStoreFault
  ScalarAccessBoardExactPmaClintNarrowCheckedWrite ScalarAccessSetupPmm ScalarAccessExecuteStore ScalarAccessPaging ScalarAccessBareTranslation
  ScalarAccessVirtualWrite ScalarAccessSourceGeometry ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessTrapHandler ScalarAccessPmaRangeComposition
  ScalarAccessOrdinaryTrapHandler BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
From RocqVMProofs.SailEquiv Require Import ActiveOpImm PrivEquiv_MretSretMacro ScalarAccessGeometry.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_clint_narrow_virtual_store_fault target w (source : word64) cs priv tlb sys s :
  let pa := scalar_clint_word_address target in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z w in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) pa in
  w = W1 \/ w = W2 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  exists trace,
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr pa) width (scalar_store_payload w source) (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s, context, sail_pc s)))
      (s, mem) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w source)
      [scalar_clint_narrow_store_fault_txn target w source] (StoreFault ExcStoreAccessFault pa [] tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_narrow_store_fault_txn target w source] sys sys.
Proof.
  intros pa mem eff width ai context Hnarrow Hhart Hprofile Hbare Hregions Hpmp Hlegal Hallow.
  destruct (scalar_exact_board_clint_narrow_checked_store_fault target w source cs priv tlb sys s
    Hnarrow Hhart Hbare Hregions Hpmp Hlegal Hallow) as (tea & twrite & Hea & Hwrite & Hsource & Hbus).
  destruct (sail_scalar_translate_bare board cs eff pa (ST.Store ST.Data) s mem
    Hprofile Hbare eq_refl) as (ttrans & Htrans).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpage & Hpage).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) (translation_active cs eff) (s, mem) tpage) in Hpage.
  rewrite Hbare in Hpage.
  destruct (sail_bare_load_fragment_fault_address board s mem ai pa pa tpage Hpage)
    as (taddr & Haddr).
  set (current := ST.register_lookup sail_priv_reg s).
  set (outcome := ST.Trap (current, context, sail_pc s)).
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  assert (Hcontext : Sail.mem_exception_context (ST.E_SAMO_Access_Fault tt) pa ai = context)
    by exact (scalar_fault_mem_context false false pa ai Hgva).
  assert (Herror : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) pa ai) (s, mem) outcome (s, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, outcome, current, sail_priv_reg, sail_pc.
    rewrite Hcontext. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Herror as (ttrap & Htrap).
  assert (Hfragment : sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr pa) width (scalar_store_payload w source)
      (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Err outcome) (s, mem) (ttrans ++ tea ++ twrite ++ taddr ++ ttrap)).
  { unfold Sail.translate_and_write_value.
    eapply sail_run_bind; [exact Htrans|].
    cbn beta iota zeta.
    assert (Hand : forall m : ST.M bool,
      ST.Defs.and_boolM (ST.returnM false) m = ST.returnM false) by reflexivity.
    assert (Hbind : forall {A B} (a : A) (k : A -> ST.M B),
      ST.Defs.bind (ST.returnM a) k = k a) by reflexivity.
    rewrite Hand, Hbind. cbn beta iota.
    eapply sail_run_bind; [exact Hea|]. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hwrite|]. cbn beta iota zeta.
    eapply sail_run_bind; [exact Haddr|].
    rewrite <- (app_nil_r ttrap).
    eapply sail_run_bind; [exact Htrap|constructor]. }
  destruct (sail_scalar_virtual_ranges_agree pa false w) as (first & second & Hsplit & _).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as (pre & Hpre).
  destruct (sail_vmem_write_addr_single_fragment handle
    ltac:(intros T e [regs memory]; reflexivity) (ST.Virtaddr pa) w ai (scalar_store_payload w source)
    (s, mem) (s, mem) current false first second pre tpage (ttrans ++ tea ++ twrite ++ taddr ++ ttrap)
    Hpre ltac:(unfold Sail.match_memory_trigger_before; rewrite SailPostlude.sail_sdtrig_disabled; reflexivity)
    eq_refl Hsplit eq_refl Hpage Hfragment) as (trace & Hvirtual & _).
  exists trace. exact (conj Hvirtual (conj Hsource Hbus)).
Qed.

Theorem scalar_exact_board_clint_narrow_store_fault_active_reflects `{FloatOps}
    target sys h s fetched step_no w (imm : mword 12) (rs1 rs2 : reg_id) tlb1 ic1 fetch_txns reentrant
    t_dispatch t_reenter t_fetch observed final trace :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let raw := encode_store w imm rs1 rs2 in
  let instruction := ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let source := read_xreg h rs2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let addr := scalar_clint_word_address target in
  let txn := scalar_clint_narrow_store_fault_txn target w source in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) addr in
  w = W1 \/ w = W2 ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  hart_scalar_paging_profile h_read ->
  hart_satp_mode_legal h_read ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  va = addr ->
  eff = PrivM ->
  pmp_check (csr_pmp cs) eff addr w AccStore = true ->
  sail_run handle (Sail.run_hart_active step_no) (sampled, mem) observed final trace ->
  exists reported,
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 4 raw (Some (I_Store w rs1 rs2 (sext64 imm))) tlb1 ic1) /\
    bus_txns_step ram_bus fetch_txns ram ram /\
    observed = ST.Step_Execute
      (ST.Trap (ST.register_lookup sail_priv_reg entry, reported, sail_pc entry),
        active_base_instruction_info sampled raw instruction reentrant) /\
    ST.Trap (ST.register_lookup sail_priv_reg entry, reported, sail_pc entry) =
      Sail.with_excinst_offset
        (ST.Trap (ST.register_lookup sail_priv_reg entry, ctx, sail_pc entry)) (ST.Virtaddr addr) /\
    final = (entry, mem) /\
    R_hart h_read entry /\ R_scalar_direct_translation_cache tlb1 entry /\
    scalar_fetch_data_reg_frame sampled entry /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w (word_to_le_bytes w source) [txn]
      (StoreFault ExcStoreAccessFault addr [] tlb1) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys.
Proof.
  intros rom ram mem sampled entry h_read raw instruction va source cs priv eff
    addr txn ctx Hnarrow Hboundary Hmatch Hdispatch Hreenter Hpaging Hsatp
    Hstatus Hpmm Hlegal Haddr Hmachine Hallow Hactive.
  pose proof Hmatch as (Hsource_fetch & Hfetch_bus & _ & Hsail_fetch & Hfetched & Hfetch_cache & Hfetch_frame).
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (Hentry : R_hart h_read entry).
  { unfold entry. apply R_hart_put_sail_nextpc.
    destruct Hfetched as [Hpc Hx Hpriv Hmc Hsc Hext Hcnt Hinh Hf Hfc Hpmp Hw Hb].
    destruct Hb. constructor; try assumption. constructor; assumption. }
  assert (Hcache : R_scalar_direct_translation_cache tlb1 entry).
  { apply (scalar_direct_cache_lookup_frame tlb1 fetched); [|exact Hfetch_cache].
    unfold entry, put_sail_nextpc. apply register_lookup_set_other. reflexivity. }
  pose proof (R_hart_no_landing_pad _ _ Hfetched) as Hlanding.
  assert (Hentry_frame : scalar_fetch_data_reg_frame sampled entry).
  { eapply scalar_fetch_data_reg_frame_trans with (s' := fetched).
    - intros r Htlb _. exact (Hfetch_frame r Htlb).
    - apply scalar_fetch_data_reg_frame_nextpc. }
  pose proof (scalar_board_sampled_data_register_frame s entry Hentry_frame) as Hframe.
  pose proof (scalar_board_controls_from_sampled_data_frame s entry Hentry_frame) as Hentry_controls.
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_controls Hpmm) as Hentry_pmm.
  assert (Hhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0).
  { rewrite (Hframe _) by (reflexivity || discriminate).
    exact (scalar_exact_boundary_mhartid _ _ _ _ Hboundary). }
  assert (Htable : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) entry =
      scalar_exact_board_pma_regions 0x80000000).
  { rewrite (Hframe _) by (reflexivity || discriminate).
    exact (scalar_exact_board_sv39_pma _ _ (scalar_exact_boundary_controls _ _ _ _ Hboundary)). }
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa entry))
    (MachineWord.N_to_word 1 1) = true).
  { unfold sail_r_misa in *. rewrite Hframe by (reflexivity || discriminate). rewrite Hmisa. reflexivity. }
  pose proof (scalar_paging_registers_from_hart h_read entry eff Hentry Hpaging Hsatp) as Hregs.
  unfold raw in Hsource_fetch. rewrite vm_decode_store in Hsource_fetch.
  assert (Hdecode : sail_run handle (Sail.ext_decode raw)
    (fetched, mem) instruction (fetched, mem) []).
  { unfold raw. rewrite (sail_decode_store w imm rs1 rs2). constructor. }
  destruct (sail_run_hart_active_matched_base_execution_inversion board step_no sampled mem
    fetched mem fetched mem raw instruction reentrant t_dispatch t_reenter t_fetch []
    observed final trace Hdispatch Hreenter Hsail_fetch Hdecode Hlanding Hactive)
    as (executed & result & t_exec & Hexec & Hexit).
  change (sail_run handle (Sail.execute_STORE imm (ST.Regidx rs2) (ST.Regidx rs1)
    (width_bytes_Z w)) (entry, mem) result executed t_exec) in Hexec.
  assert (Hbare : translation_active cs eff = false) by (rewrite Hmachine; reflexivity).
  destruct (scalar_exact_board_clint_narrow_virtual_store_fault target w source cs priv tlb1 sys entry
    Hnarrow Hhartid Hregs Hbare Htable (R_hart_pmp _ _ Hentry) Hlegal Hallow)
    as (tfault & Hfault & Hsource_data & Hbus).
  destruct (sail_scalar_access_setup_from_pmm_profile board h_read entry mem true w rs1 imm
    Hentry Hstatus Hregs HS Hentry_pmm) as (tinfo & taddr & _ & Hinfo & Haddress & _).
  assert (Haddr_read : bv_add (read_xreg h_read rs1) (sext64 imm) = addr) by exact Haddr.
  rewrite Haddr_read in Haddress.
  destruct (sail_rX_bits_runs reject_effects entry rs2) as (tread & Hsource_reg).
  rewrite <- (R_hart_xregs _ _ Hentry rs2) in Hsource_reg.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsource_reg) as Hread_reg.
  destruct (sail_execute_store_trap_from_virtual handle ltac:(intros T e [regs physical]; reflexivity)
    imm (ST.Regidx rs1) (ST.Regidx rs2) w source _ (ST.Virtaddr addr)
    (ST.register_lookup sail_priv_reg entry) ctx (sail_pc entry)
    (entry, mem) (entry, mem) (entry, mem) (entry, mem) tread tinfo taddr tfault
    Hread_reg Hinfo Haddress Hfault) as (reported & Hcanonical & _ & Hoffset).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexec Hcanonical) as (Htrap & Hend & _).
  rewrite Htrap in Hexit. destruct Hexit as (Hobs & Hendpoint).
  rewrite Hendpoint, Hend.
  exists reported.
  split; [exact Hsource_fetch|]. split; [exact Hfetch_bus|].
  split; [exact Hobs|]. split; [exact Hoffset|]. split; [reflexivity|].
  split; [exact Hentry|]. split; [exact Hcache|]. split; [exact Hentry_frame|].
  split; [|exact Hbus].
  change (store_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w (word_to_le_bytes w source) [txn]
    (StoreFault ExcStoreAccessFault addr [] tlb1)).
  rewrite Haddr. exact Hsource_data.
Qed.
