(** * A reserved virtual read reports the translated physical PMP denial *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan
  PCBridge ClockBridge ScalarAccessPaging ScalarAccessFaultAddress ScalarAccessAlignedLoadPmpRun
  ScalarAccessLrSetup ScalarAccessAtomicVirtualTranslationFault ScalarAccessBoardAtomicGeometry
  ScalarAccessOrdinaryTrapHandler ScalarAccessBoardExactPma ScalarAccessBoardExactPmaLrPmpFault.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_translate_and_read_reserved_physical_fault {S} (handle : effect_handler_on S)
    (va : vaddr) (pa fault : paddr) width aq rl ai pbmt meta e target outcome
    state translated checked addressed final translate_trace read_trace address_trace trap_trace :
  let priv := ST.AccessInfo_eff_privilege ai in
  let access := ST.LoadReserved (aq, rl, ST.Data) in
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) access priv)
    state (Values.Ok (ST.Physaddr pa, pbmt, meta)) translated translate_trace ->
  sail_run handle (Sail.mem_read access pbmt priv (ST.Physaddr pa) width aq (aq && rl) true)
    translated (Values.Err (ST.Physaddr fault, e)) checked read_trace ->
  sail_run handle (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr fault))
    checked target addressed address_trace ->
  sail_run handle (Sail.memory_exception e target ai) addressed outcome final trap_trace ->
  sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va) width access ai aq (aq && rl) true)
    state (Values.Err outcome) final (translate_trace ++ read_trace ++ address_trace ++ trap_trace).
Proof.
  intros priv access Htranslate Hread Haddress Htrap.
  unfold Sail.translate_and_read_value.
  eapply sail_run_bind; [exact Htranslate |].
  cbn beta iota zeta. eapply sail_run_bind; [exact Hread |].
  cbn beta iota zeta. eapply sail_run_bind; [exact Haddress |].
  rewrite <- (app_nil_r trap_trace).
  eapply sail_run_bind; [exact Htrap | constructor].
Qed.

Theorem sail_board_lr_virtual_pmp_denied_from_runs board pre translated mem va pa aw aq rl ai
    paged tpage ttrans tread taddr :
  let handle := sail_scalar_physical_effects board in
  let w := atomic_width_to_access aw in
  let bytes := width_bytes_Z w in
  let access := ST.LoadReserved (aq, rl, ST.Data) in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) va in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) in
  is_aligned va w = true ->
  Sail.access_is_gva ai = false ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, mem) paged (pre, mem) tpage ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) access (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.mem_read access ST.PBMT_PMA (ST.AccessInfo_eff_privilege ai)
    (ST.Physaddr pa) bytes aq (aq && rl) true)
    (translated, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (translated, mem) tread ->
  sail_run handle (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr pa))
    (translated, mem) va (translated, mem) taddr ->
  exists trace, sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) bytes access ai aq (aq && rl) true)
    (pre, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros handle w bytes access ctx outcome Halign Hgva Hpage Htranslate Hread Haddress.
  assert (Htrap : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_Load_Access_Fault tt) va ai) (translated, mem)
    outcome (translated, mem) ttrap).
  { unfold Sail.memory_exception, Sail.mem_exception_context. rewrite Hgva.
    unfold Sail.trap, outcome, ctx, scalar_address_exception_context, sail_priv_reg, sail_pc.
    eexists. econstructor; [reflexivity |]. econstructor; [reflexivity | constructor]. }
  destruct Htrap as (ttrap & Htrap).
  pose proof (sail_translate_and_read_reserved_physical_fault handle va pa pa bytes aq rl ai
    ST.PBMT_PMA tt (ST.E_Load_Access_Fault tt) va outcome
    (pre, mem) (translated, mem) (translated, mem) (translated, mem) (translated, mem)
    ttrans tread taddr ttrap Htranslate Hread Haddress Htrap) as Hvirtual.
  destruct (sail_aligned_atomic_virtual_geometry va aw Halign) as [Haligned Hsplit].
  assert (Hpre : exists tpre,
    sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) (pre, mem)
      (ST.register_lookup sail_priv_reg pre) (pre, mem) tpre).
  { eexists. eapply SailRunNext with (s1 := (pre, mem)); [reflexivity | constructor]. }
  destruct Hpre as (tpre & Hpre).
  destruct (sail_vmem_read_addr_reserved_fault handle ltac:(intros T err [regs memory]; reflexivity)
    (ST.Virtaddr va) w ai aq rl (pre, mem) (translated, mem) (ST.register_lookup sail_priv_reg pre)
    paged bytes 0 tpre tpage _ outcome Hpre
    (sail_lr_memory_trigger_before_disabled _ _ _ _) Haligned Hsplit Hpage Hvirtual)
    as (trace & Hrun & _).
  now exists trace.
Qed.

Theorem sail_exact_board_lr_virtual_pmp_denied_after_translation
    ram_size cs pre translated rom ram va pa priv aq rl aw ttrans :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let w := atomic_width_to_access aw in
  let access := ST.LoadReserved (aq, rl, ST.Data) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv priv;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) va in
  0 < ram_size <= 0x80000000 ->
  scalar_paging_registers cs priv pre ->
  scalar_paging_registers cs priv translated ->
  (translation_active cs priv = false -> pa = va) ->
  is_aligned va w = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  is_aligned pa w = true ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccLoad = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) access (pmp_sail_priv priv))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  exists trace, sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) access ai aq (aq && rl) true)
    (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
    (translated, mem) trace.
Proof.
  intros board mem handle w access ai ctx Hsize Hpre Hpost Hbare Halign Hrange Halign_phys
    Hpmp Hlegal Hdeny Htable Htranslate.
  destruct (sail_exact_board_lr_pmp_denied_read ram_size cs translated rom ram pa priv aq rl aw
    Hsize Hrange Halign_phys Hpmp Hlegal Hdeny Htable) as (tread & Hread).
  destruct (sail_scalar_is_vmem_active_board board mem cs priv pre Hpre) as (tpage & Hpage).
  destruct (sail_scalar_is_vmem_active_board board mem cs priv translated Hpost)
    as (tpage_translated & Hpage_translated).
  assert (Hgva : Sail.access_is_gva ai = false) by (destruct priv; reflexivity).
  assert (Haddress : exists taddr,
    sail_run handle (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr pa))
      (translated, mem) va (translated, mem) taddr).
  { destruct (translation_active cs priv) eqn:Hmode.
    - pose proof (sail_scalar_fault_address_paged handle ai va pa pa
        (translated, mem) tpage_translated Hpage_translated) as Haddr.
      unfold scalar_fault_address in Haddr. rewrite Z.sub_diag, bv_add_Z_0 in Haddr.
      now exists tpage_translated.
    - rewrite <- (Hbare eq_refl).
      exact (sail_bare_aligned_load_fault_address board translated mem ai pa
        tpage_translated Hpage_translated). }
  destruct Haddress as (taddr & Haddress).
  exact (sail_board_lr_virtual_pmp_denied_from_runs board pre translated mem va pa aw aq rl ai
    (translation_active cs priv) tpage ttrans tread taddr Halign Hgva Hpage Htranslate Hread Haddress).
Qed.
