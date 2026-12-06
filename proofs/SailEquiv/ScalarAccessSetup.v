(** * Related effective address, privilege and paging setup for scalar memory accesses *)
From Stdlib Require Import ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  MachineRegisterEquiv ScalarAccessPmaRangeComposition SailScalarPhysicalBus
  ScalarAccessAddressing ScalarAccessPaging ScalarMstatusModePreservation ScalarPagingProfilePreservation.

Open Scope Z_scope.

Theorem sail_scalar_access_setup cfg h s mem (store : bool) w rs (imm : mword 12) pmlen_trace :
  let access := if store then ST.Store ST.Data else ST.Load ST.Data in
  let acc := if store then AccStore else AccLoad in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) acc in
  let info := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
                 ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let handle := sail_scalar_physical_effects cfg in
  R_hart h s ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sail_run handle (Sail.get_pmlen access (pmp_sail_priv eff))
    (s, mem) 0 (s, mem) pmlen_trace ->
  scalar_paging_registers cs eff s ->
  exists info_trace address_trace paging_trace,
    sail_run handle (Sail.default_access_info access)
      (s, mem) info (s, mem) info_trace /\
    sail_run handle
      (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm) access info (width_bytes_Z w))
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (s, mem) address_trace /\
    sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege info))
      (s, mem) (translation_active cs eff) (s, mem) paging_trace.
Proof.
  intros access acc cs eff info va handle Hrelated Hstatus_mode Hmask Hprofile.
  destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus_mode) as [Hmpv Hmpp].
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs h s Hrelated)) as Hstatus.
  assert (Hcur : ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = pmp_sail_priv (hart_priv h)).
  { pose proof (R_hart_privilege h s Hrelated) as Hpriv.
    unfold R_privilege in Hpriv. destruct (hart_priv h); exact Hpriv. }
  destruct (sail_scalar_default_access_info cfg s mem cs (hart_priv h) store 0 pmlen_trace
    Hstatus Hcur Hmpv Hmpp Hmask) as [info_trace Hinfo].
  destruct (sail_scalar_satp_mode_agrees reject_effects cs eff s Hprofile) as [mode_trace Hmode].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    cfg mem _ _ _ _ _ _ Hmode) as Hmode_board.
  destruct (sail_scalar_transformed_address cfg h s mem rs imm access info w eff _ mode_trace
    (R_hart_xregs h s Hrelated) eq_refl eq_refl Hmode_board) as [address_trace Haddr].
  destruct (sail_scalar_is_vmem_active_board cfg mem cs eff s Hprofile) as [paging_trace Hpaging].
  exists info_trace, address_trace, paging_trace. auto.
Qed.

Theorem sail_scalar_access_setup_from_reachable `{FloatOps}
    board pc dtb ram disk sectors sys hid h s mem (store : bool) w rs (imm : mword 12) pmlen_trace :
  let access := if store then ST.Store ST.Data else ST.Load ST.Data in
  let acc := if store then AccStore else AccLoad in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) acc in
  let info := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
                 ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let handle := sail_scalar_physical_effects board in
  clos_refl_trans SysState (fun before after => exists ev, sys_step board before ev after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  sys_harts sys !! hid = Some h ->
  R_hart h s ->
  sail_run handle (Sail.get_pmlen access (pmp_sail_priv eff))
    (s, mem) 0 (s, mem) pmlen_trace ->
  exists info_trace address_trace paging_trace,
    sail_run handle (Sail.default_access_info access)
      (s, mem) info (s, mem) info_trace /\
    sail_run handle
      (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm) access info (width_bytes_Z w))
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (s, mem) address_trace /\
    sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege info))
      (s, mem) (translation_active cs eff) (s, mem) paging_trace.
Proof.
  intros access acc cs eff info va handle Hreachable Hlookup Hrelated Hmask.
  pose proof (reachable_system_scalar_mstatus_mode_legal board pc dtb ram disk sectors sys
    Hreachable hid h Hlookup) as Hstatus.
  pose proof (scalar_paging_registers_from_reachable board pc dtb ram disk sectors sys hid h s eff
    Hreachable Hlookup Hrelated) as Hpaging.
  exact (sail_scalar_access_setup board h s mem store w rs imm pmlen_trace Hrelated Hstatus Hmask Hpaging).
Qed.
