(** * Discharge the generated pointer-masking lookup in scalar access setup *)
From Stdlib Require Import ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  IrqEquivTimerProfile SailScalarPhysicalBus ScalarAccessPaging ScalarAccessSetup
  ScalarAccessPointerMask ScalarMstatusModePreservation.

Open Scope Z_scope.

Theorem sail_scalar_access_setup_from_pmm_profile cfg h s mem (store : bool) w rs (imm : mword 12) :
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
  scalar_paging_registers cs eff s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  exists info_trace address_trace paging_trace,
    sail_run handle (Sail.default_access_info access)
      (s, mem) info (s, mem) info_trace /\
    sail_run handle
      (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm) access info (width_bytes_Z w))
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (s, mem) address_trace /\
    sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege info))
      (s, mem) (translation_active cs eff) (s, mem) paging_trace.
Proof.
  intros access acc cs eff info va handle Hhart Hstatus Hprofile HS Hfields.
  destruct (sail_scalar_pmlen_from_disabled_fields cfg s mem eff store HS Hfields) as [tp Hpmlen].
  exact (sail_scalar_access_setup cfg h s mem store w rs imm tp Hhart Hstatus Hpmlen Hprofile).
Qed.
