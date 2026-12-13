(** * Virtual store fault after an optional CLINT timer word write *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  HartStateEquiv PmpEquiv Sv39EquivPmpScan ScalarAccessBoardExactPma PCBridge ClockBridge
  ScalarAccessBoardExactPmaClintWordPlusTwoLoadFault ScalarAccessBoardExactPmaClintWordPlusTwoStoreSource
  ScalarAccessBoardExactPmaClintW8PlusFourLoadSource ScalarAccessBoardExactPmaClintW8PlusFourStoreSource
  ScalarAccessBoardExactPmaClintW8PlusFourStoreFault ClintEquiv_TimerW4Store ClintEquiv_Profile SailIrqUpdate
  ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessExecuteStore ScalarAccessPaging ScalarAccessBareTranslation ScalarAccessVirtualWrite
  EcallEbreakEquiv ScalarAccessSourceGeometry ScalarAccessGeometry ScalarAccessOrdinaryTrapHandler ScalarAccessTrapHandler.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_clint_w8_plus_four_store_registers target sys s (source : word64) : ST.regstate :=
  match target with
  | Some timer => sail_clint_timer_word_store_registers
      (scalar_clint_w8_plus_four_timer_compare timer) true (sys_clint sys) s
      (scalar_store_payload W4 source)
  | None => s
  end.

Lemma scalar_clint_w8_plus_four_store_register_frame target sys s source q :
  q <> r_mtime -> q <> r_mtimecmp ->
  ST.register_lookup q (scalar_clint_w8_plus_four_store_registers target sys s source) =
    ST.register_lookup q s.
Proof.
  intros Htime Hcmp. destruct target as [timer|]; [|reflexivity].
  cbn [scalar_clint_w8_plus_four_store_registers sail_clint_timer_word_store_registers].
  destruct (scalar_clint_w8_plus_four_timer_compare timer);
    apply register_lookup_set_other, register_beq_false_of_neq; assumption.
Qed.

Theorem scalar_exact_board_clint_w8_plus_four_virtual_store_fault target (source : word64) cs priv tlb sys s :
  let pa := scalar_clint_w8_plus_four_load_addr target in
  let fault := scalar_clint_w8_plus_four_fault_addr target in
  let txns := scalar_clint_w8_plus_four_store_txns target source in
  let written := scalar_clint_w8_plus_four_store_sys target sys source in
  let middle := scalar_clint_w8_plus_four_store_registers target sys s source in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z W8 in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_clint_hart_zero (sys_clint sys) s ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = true ->
  exists trace,
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr pa) width (scalar_store_payload W8 source) (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s, context, sail_pc s)))
      (middle, mem) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8 (word_to_le_bytes W8 source)
      txns (StoreFault ExcStoreAccessFault fault [] tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      txns sys written /\
    R_clint_hart_zero (sys_clint written) middle.
Proof.
  intros pa fault txns written middle mem eff width ai context Hhart Hprofile Hbare Hregions Hclint Hpmp Hlegal Hallowed Hafter.
  destruct (scalar_exact_board_clint_w8_plus_four_checked_store_fault target source cs priv tlb sys s
    Hhart Hbare Hregions Hclint Hpmp Hlegal Hallowed Hafter) as (tea & twrite & Hea & Hwrite & Hsource & Hbus & Hrelated).
  destruct (sail_scalar_translate_bare board cs eff pa (ST.Store ST.Data) s mem
    Hprofile Hbare eq_refl) as (ttrans & Htrans).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpage & Hpage).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) (translation_active cs eff) (s, mem) tpage) in Hpage.
  rewrite Hbare in Hpage.
  assert (Hframe : forall q, q <> r_mtime -> q <> r_mtimecmp ->
    ST.register_lookup q middle = ST.register_lookup q s).
  { unfold middle. apply scalar_clint_w8_plus_four_store_register_frame. }
  assert (Hpost_profile : scalar_paging_registers cs eff middle).
  { intro Hnonmachine. pose proof (Hprofile Hnonmachine) as Hbefore.
    unfold scalar_paging_registers in Hprofile.
    now rewrite !Hframe by discriminate. }
  destruct (sail_scalar_is_vmem_active_board board mem cs eff middle Hpost_profile) as (tpost & Hpost).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (middle, mem) (translation_active cs eff) (middle, mem) tpost) in Hpost.
  rewrite Hbare in Hpost.
  destruct (sail_bare_load_fragment_fault_address board middle mem ai pa fault tpost Hpost)
    as (taddr & Haddr).
  set (current := ST.register_lookup sail_priv_reg s).
  set (outcome := ST.Trap (current, context, sail_pc s)).
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  assert (Hcontext : Sail.mem_exception_context (ST.E_SAMO_Access_Fault tt) fault ai = context)
    by exact (scalar_fault_mem_context false false fault ai Hgva).
  assert (Herror : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) fault ai) (middle, mem) outcome (middle, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, outcome, current, sail_priv_reg, sail_pc.
    rewrite Hcontext.
    eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|].
    rewrite !Hframe by discriminate. constructor. }
  destruct Herror as (ttrap & Htrap).
  assert (Hfragment : sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr pa) width (scalar_store_payload W8 source)
      (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Err outcome) (middle, mem) (ttrans ++ tea ++ twrite ++ taddr ++ ttrap)).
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
  destruct (sail_scalar_virtual_ranges_agree pa false W8) as (first & second & Hsplit & _).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as (pre & Hpre).
  destruct (sail_vmem_write_addr_single_fragment handle
    ltac:(intros T e [regs memory]; reflexivity) (ST.Virtaddr pa) W8 ai (scalar_store_payload W8 source)
    (s, mem) (middle, mem) current false first second pre tpage (ttrans ++ tea ++ twrite ++ taddr ++ ttrap)
    Hpre ltac:(unfold Sail.match_memory_trigger_before; rewrite SailPostlude.sail_sdtrig_disabled; reflexivity)
    eq_refl Hsplit eq_refl Hpage Hfragment) as (trace & Hvirtual & _).
  exists trace. exact (conj Hvirtual (conj Hsource (conj Hbus Hrelated))).
Qed.

