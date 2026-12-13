(** * Board-profile generated execution for misaligned LR.W/D and SC.W/D *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge
  HartStateEquiv MachineRegisterEquiv PmpEquiv IrqEquivTimerProfile XRegBridge
  SailScalarPhysicalBus ScalarAccessPaging ScalarAccessPointerMask
  ScalarPagingProfilePreservation SatpModePreservation ScalarAccessLrSetup ScalarAccessLrPmlen ScalarAccessScSetup ScalarAccessBareTranslation
  ScalarMstatusModePreservation ScalarAccessVirtualRead ScalarAccessPmaRangeComposition
  ScalarAccessOrdinaryTrapHandler ScalarAccessAmoMisaligned ScalarAccessLrScMisaligned
  ScalarAccessExecuteStore.

Open Scope Z_scope.

Lemma scalar_address_trap_offset_at_base exception va priv pc :
  Sail.with_excinst_offset (ST.Trap (priv, scalar_address_exception_context exception va, pc))
    (ST.Virtaddr va) =
  ST.Trap (priv, scalar_address_exception_context exception va, pc).
Proof.
  unfold Sail.with_excinst_offset, scalar_address_exception_context,
    Sail.make_exception_context, Sail.bits_of_virtaddr.
  cbn [ST.ExceptionContext_excinfo ST.ExceptionContext_trap
    ST.ExceptionContext_excinfo_is_gva ST.ExceptionContext_excinfo2
    ST.ExceptionContext_excinst ST.ExceptionContext_ext].
  assert (Hzero : @sub_vec 64 va va = Z_to_bv 64 0).
  { apply bv_eq.
    unfold Operators_mwords.sub_vec, Operators_mwords.word_binop, MachineWord.sub.
    rewrite bv_sub_unsigned, Z.sub_diag. reflexivity. }
  assert (Htrunc : @vector_truncate 64 (Z_to_bv 64 0) 5 = Sail.zeros' 5).
  { apply bv_eq. vm_compute. reflexivity. }
  now rewrite Hzero, Htrunc.
Qed.

Local Lemma scalar_board_atomic_address_report board s mem ai exception va :
  Sail.access_is_gva ai = false ->
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.memory_exception exception va ai) (s, mem)
    (ST.Trap (ST.register_lookup sail_priv_reg s, scalar_address_exception_context exception va,
      sail_pc s)) (s, mem) trace.
Proof.
  intro Hgva. unfold Sail.memory_exception, Sail.mem_exception_context. rewrite Hgva.
  unfold Sail.trap, sail_priv_reg, sail_pc.
  eexists. econstructor; [reflexivity |]. econstructor; [reflexivity | constructor].
Qed.

Theorem sail_board_lr_misaligned_body_from_profile board h s mem aw aq rl rs1 rd :
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := read_xreg h rs1 in
  let w := atomic_width_to_access aw in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) va in
  let result := ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s) in
  R_hart h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = false ->
  exists trace, sail_run handle
    (Sail.execute (ST.LOADRES (aq, rl, ST.Regidx rs1, width_bytes_Z w, ST.Regidx rd)))
    (s, mem) result (s, mem) trace.
Proof.
  intros handle cs priv eff va w ctx result Hrel Hprofile Hsatp Hstatus HS Hpmm Halign.
  pose proof (scalar_paging_registers_from_hart h s eff Hrel Hprofile Hsatp) as Hpaging.
  destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)) as Hstatus_reg.
  assert (Hcur : ST.register_lookup sail_priv_reg s = pmp_sail_priv priv).
  { exact (R_hart_privilege _ _ Hrel). }
  destruct (sail_scalar_lr_pmlen_from_disabled_fields board s mem eff aq rl HS Hpmm)
    as (tpmlen & Hpmlen).
  destruct (sail_scalar_satp_mode_agrees reject_effects cs eff s Hpaging) as (tmode & Hmode).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hmode) as Hphysical_mode.
  destruct (sail_scalar_lr_setup board h s mem cs priv aq rl rs1 (Z_to_bv 12 0) w
    0 tpmlen _ tmode (R_hart_xregs _ _ Hrel) Hstatus_reg Hcur Hmpv Hmpp
    Hpmlen eq_refl Hphysical_mode) as (ti & ta & Hinfo & Haddr).
  pose (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hzero : bv_add va (sext64 (Z_to_bv 12 0)) = va).
  { change (@add_vec_int 64 va 0 = va). apply ScalarAccessVirtualRead.add_addr_zero. }
  change (sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs1) (@Sail.sign_extend' 12 64 (Z_to_bv 12 0))
      (ST.LoadReserved (aq, rl, ST.Data)) ai (width_bytes_Z w))
    (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add va (sext64 (Z_to_bv 12 0)))))
    (s, mem) ta) in Haddr.
  rewrite Hzero in Haddr.
  assert (Hread_priv : exists tp,
    sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) (s, mem)
      (ST.register_lookup sail_priv_reg s) (s, mem) tp).
  { eexists. eapply SailRunNext with (s1 := (s, mem)); [reflexivity | constructor]. }
  destruct Hread_priv as (tp & Hpriv).
  assert (Hgva : Sail.access_is_gva ai = false).
  { unfold ai, Sail.access_is_gva. cbn beta iota zeta. destruct eff; reflexivity. }
  destruct (scalar_board_atomic_address_report board s mem ai (ST.E_Load_Access_Fault tt) va
    Hgva) as (tf & Hfault).
  destruct (sail_execute_lr_misaligned handle ltac:(intros T e [regs memory]; reflexivity)
    aq rl rs1 rd aw (ST.Virtaddr va) ai (s, mem) (s, mem) (s, mem) (s, mem)
    (ST.register_lookup sail_priv_reg s) ti ta tp tf result
    (sail_atomic_vaddr_misaligned va aw Halign) Hinfo Haddr Hpriv Hfault) as (te & Hexecute).
  assert (Hoffset : Sail.with_excinst_offset result (ST.Virtaddr va) = result).
  { exact (scalar_address_trap_offset_at_base (ST.E_Load_Access_Fault tt) va
      (ST.register_lookup sail_priv_reg s) (sail_pc s)). }
  exists te.
  exact (eq_rect _ (fun out => sail_run handle (Sail.execute_LOADRES aq rl
    (ST.Regidx rs1) (width_bytes_Z w) (ST.Regidx rd)) (s, mem) out (s, mem) te)
    Hexecute _ Hoffset).
Qed.

Theorem sail_board_sc_misaligned_body_from_profile board h s mem aw aq rl rs1 rs2 rd :
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := read_xreg h rs1 in
  let w := atomic_width_to_access aw in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  let result := ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s) in
  R_hart h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = false ->
  exists trace, sail_run handle
    (Sail.execute (ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w, ST.Regidx rd)))
    (s, mem) result (s, mem) trace.
Proof.
  intros handle cs priv eff va w ctx result Hrel Hprofile Hsatp Hstatus HS Hpmm Halign.
  pose proof (scalar_paging_registers_from_hart h s eff Hrel Hprofile Hsatp) as Hpaging.
  destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)) as Hstatus_reg.
  assert (Hcur : ST.register_lookup sail_priv_reg s = pmp_sail_priv priv).
  { exact (R_hart_privilege _ _ Hrel). }
  destruct (sail_scalar_sc_pmlen_from_disabled_fields board s mem eff aq rl HS Hpmm)
    as (tpmlen & Hpmlen).
  destruct (sail_scalar_satp_mode_agrees reject_effects cs eff s Hpaging) as (tmode & Hmode).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hmode) as Hphysical_mode.
  destruct (sail_scalar_sc_setup board h s mem cs priv aq rl rs1 (Z_to_bv 12 0) w
    0 tpmlen _ tmode (R_hart_xregs _ _ Hrel) Hstatus_reg Hcur Hmpv Hmpp
    Hpmlen eq_refl Hphysical_mode) as (ti & ta & Hinfo & Haddr).
  pose (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hzero : bv_add va (sext64 (Z_to_bv 12 0)) = va).
  { change (@add_vec_int 64 va 0 = va). apply ScalarAccessVirtualRead.add_addr_zero. }
  change (sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs1) (@Sail.sign_extend' 12 64 (Z_to_bv 12 0))
      (ST.StoreConditional (aq, rl, ST.Data)) ai (width_bytes_Z w))
    (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add va (sext64 (Z_to_bv 12 0)))))
    (s, mem) ta) in Haddr.
  rewrite Hzero in Haddr.
  assert (Hread_priv : exists tp,
    sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) (s, mem)
      (ST.register_lookup sail_priv_reg s) (s, mem) tp).
  { eexists. eapply SailRunNext with (s1 := (s, mem)); [reflexivity | constructor]. }
  destruct Hread_priv as (tp & Hpriv).
  assert (Hgva : Sail.access_is_gva ai = false).
  { unfold ai, Sail.access_is_gva. cbn beta iota zeta. destruct eff; reflexivity. }
  destruct (scalar_board_atomic_address_report board s mem ai (ST.E_SAMO_Access_Fault tt) va
    Hgva) as (tf & Hfault).
  set (data := read_xreg h rs2).
  set (payload := scalar_store_payload w data).
  assert (Hvmem_addr : sail_run handle
    (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) payload
      (ST.StoreConditional (aq, rl, ST.Data)) ai (andb aq rl) rl true)
    (s, mem) (Values.Err result) (s, mem) (tp ++ tf)%list).
  { exact (sail_vmem_sc_misaligned handle ltac:(intros T e [regs memory]; reflexivity)
      aq rl (ST.Virtaddr va) (width_bytes_Z w) payload ai (s, mem) (s, mem) (s, mem)
      (ST.register_lookup sail_priv_reg s) tp tf result
      (sail_atomic_vaddr_misaligned va aw Halign) Hpriv Hfault). }
  pose proof (sail_vmem_write_sc_misaligned handle ltac:(intros T e [regs memory]; reflexivity)
    (ST.Regidx rs1) (Sail.zeros' 64) w aq rl (ST.Virtaddr va) ai payload
    (s, mem) (s, mem) (s, mem) result ti ta (tp ++ tf)%list Hinfo Haddr Hvmem_addr) as Hvmem.
  assert (Hoffset : Sail.with_excinst_offset result (ST.Virtaddr va) = result).
  { exact (scalar_address_trap_offset_at_base (ST.E_SAMO_Access_Fault tt) va
      (ST.register_lookup sail_priv_reg s) (sail_pc s)). }
  pose proof (eq_rect _ (fun out => sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (Sail.zeros' 64) (width_bytes_Z w)
      payload (ST.StoreConditional (aq, rl, ST.Data)) (andb aq rl) rl true)
    (s, mem) (Values.Err out) (s, mem) (ti ++ ta ++ tp ++ tf)%list)
    Hvmem _ Hoffset) as Hvmem'.
  destruct (sail_rX_bits_runs reject_effects s rs2) as (tr & Hread).
  rewrite <- (R_hart_xregs _ _ Hrel rs2) in Hread.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hread) as Hread_data.
  exact (sail_execute_sc_misaligned_from_vmem handle aw aq rl rs1 rs2 rd data
    (s, mem) (s, mem) result tr _ Hread_data Hvmem').
Qed.
