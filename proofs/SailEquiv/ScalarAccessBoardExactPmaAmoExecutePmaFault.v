(** * Generated AMO stops at a PMA-denied physical write announcement *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv PmpEquiv
  Sv39EquivPmpScan PCBridge ClockBridge IrqEquivTimerProfile ScalarAccessPaging
  ScalarAccessPointerMask ScalarMstatusModePreservation MemComposition
  ScalarAccessFaultAddress ScalarAccessAlignedLoadPmpRun ScalarAccessBoardAtomicGeometry
  ScalarAccessOrdinaryTrapHandler AmoEquivRam ScalarAccessAmoExecute ScalarAccessBoardPagedAmoExecute
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAmoPmaFault
  ScalarAccessBoardExactPmaAmoExecutePmpFault.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_exact_board_amo_execute_pma_denied_after_translation
    ram_size h pre translated rom ram pa aw op aq rl rs1 rs2 rd ttranslate :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccAMO in
  let va := read_xreg h rs1 in
  let w := atomic_width_to_access aw in
  let sop := sail_amoop_of_vm op in
  let access := sail_amo_access sop aq rl in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) in
  0 < ram_size <= 0x80000000 ->
  R_hart h pre ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa pre)) ('b"1") = true ->
  scalar_pmm_disabled pre eff ->
  scalar_paging_registers cs eff pre ->
  scalar_paging_registers cs eff translated ->
  (translation_active cs eff = false -> pa = va) ->
  is_aligned va w = true ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccAMO = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  pma_check_access cfg pa w AccAMO false false = None ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) access (pmp_sail_priv eff))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttranslate ->
  exists trace, sail_run handle
    (Sail.execute (ST.AMO (sop, aq, rl, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w, ST.Regidx rd)))
    (pre, mem) outcome (translated, mem) trace.
Proof.
  intros board cfg mem handle cs priv eff va w sop access ctx outcome Hsize Hrel Hstatus HS Hpmm Hpre Hpost
    Hbare Halign Hpmp Hlegal Hallow Htable Hdeny Htranslate.
  destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  destruct (sail_board_amo_setup_from_profile board h pre mem sop aq rl rs1 aw
    (R_hart_xregs _ _ Hrel) (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel))
    (R_hart_privilege _ _ Hrel) Hmpv Hmpp HS Hpmm Hpre) as (ti & ta & tp & Hinfo & Haddr & Hpriv).
  destruct (sail_exact_board_amo_phys_pma_denied ram_size cs translated rom ram pa aw eff sop aq rl
    Hsize Hpmp Hlegal Hallow Htable Hdeny) as (tdeny & Hdenied).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff translated Hpost) as (tpage & Hpage).
  assert (Haddress : exists taddr,
    sail_run handle (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr pa))
      (translated, mem) va (translated, mem) taddr).
  { destruct (translation_active cs eff) eqn:Hmode.
    - pose proof (sail_scalar_fault_address_paged handle ai va pa pa (translated, mem) tpage Hpage) as Haddr'.
      unfold scalar_fault_address in Haddr'. rewrite Z.sub_diag, bv_add_Z_0 in Haddr'.
      now exists tpage.
    - rewrite <- (Hbare eq_refl).
      exact (sail_bare_aligned_load_fault_address board translated mem ai pa tpage Hpage). }
  destruct Haddress as (taddr & Haddress).
  assert (Htrap : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) va ai) (translated, mem)
    outcome (translated, mem) ttrap).
  { assert (Hgva : Sail.access_is_gva ai = false) by (destruct eff; reflexivity).
    unfold Sail.memory_exception, Sail.mem_exception_context. rewrite Hgva.
    unfold Sail.trap, outcome, ctx, scalar_address_exception_context, sail_priv_reg, sail_pc.
    eexists. econstructor; [reflexivity |]. econstructor; [reflexivity | constructor]. }
  destruct Htrap as (ttrap & Htrap).
  destruct (sail_aligned_atomic_virtual_geometry va aw Halign) as [Haligned _].
  eexists.
  exact (sail_execute_amo_from_announcement_fault handle ltac:(intros T err [regs memory]; reflexivity)
    op aw aq rl rs1 rs2 rd (ST.Virtaddr va) pa ai (pmp_sail_priv priv) va outcome
    (pre, mem) (pre, mem) (pre, mem) (translated, mem) (translated, mem) (translated, mem) (translated, mem)
    ti ta tp ttranslate tdeny taddr ttrap Haligned Hinfo Haddr Hpriv Htranslate Hdenied Haddress Htrap).
Qed.
