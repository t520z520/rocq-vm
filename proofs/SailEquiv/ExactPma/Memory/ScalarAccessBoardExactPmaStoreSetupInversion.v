(** * Recover a related STORE access profile from the actual generated setup *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailScalarPhysicalBus PmpEquiv HartStateEquiv MachineRegisterEquiv
  IrqEquivTimerProfile ScalarAccessPointerMask ScalarAccessSetupPmm
  ScalarMstatusModePreservation ScalarPagingProfilePreservation SatpModePreservation.

Open Scope Z_scope.

Theorem sail_exact_board_store_setup_inversion ram_size h s mem w rs (imm : mword 12)
    ai address configured addressed t_info t_addr :
  let board := sail_rva20s64_board_config ram_size in
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let info := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  R_hart h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  sail_run handle (Sail.default_access_info (ST.Store ST.Data))
    (s, mem) ai configured t_info ->
  sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm)
      (ST.Store ST.Data) ai (width_bytes_Z w))
    configured address addressed t_addr ->
  ai = info /\
  configured = (s, mem) /\
  address = ST.Ext_DataAddr_OK (ST.Virtaddr va) /\
  addressed = (s, mem) /\
  exists t_paging,
    sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege info))
      (s, mem) (translation_active cs eff) (s, mem) t_paging.
Proof.
  intros board handle cs eff info va Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr.
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hregisters.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true).
  { destruct Hpaging as [Hmisa _].
    pose proof (R_mc_misa _ _ (R_hart_machine_csrs h s Hhart)) as Hrelated.
    change (ST.register_lookup sail_r_misa s = csr_misa cs) in Hrelated.
    change (csr_misa cs = rva20s64_misa) in Hmisa.
    rewrite Hrelated, Hmisa. vm_compute. reflexivity. }
  destruct (sail_scalar_access_setup_from_pmm_profile board h s mem true w rs imm
    Hhart Hstatus Hregisters HS Hpmm) as (info_trace & addr_trace & paging_trace & Hexpected_info
      & Hexpected_addr & Hexpected_paging).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hinfo Hexpected_info)
    as (Hai & Hconfigured & _).
  subst ai configured.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Haddr Hexpected_addr)
    as (Haddress & Haddressed & _).
  refine (conj eq_refl (conj eq_refl (conj Haddress (conj Haddressed _)))).
  exists paging_trace. exact Hexpected_paging.
Qed.
