(** * Generated address setup for a Bare W8 CLINT mtime load *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailScalarPhysicalBus
  SailPhysicalBus HartStateEquiv PmpEquiv ScalarAccessSetupPmm ScalarMstatusModePreservation ScalarAccessPaging ScalarAccessPointerMask IrqEquivTimerProfile.

Open Scope Z_scope.

Local Definition board_mtime_pa : paddr := Z_to_bv 64 0x0200BFF8.

(** Under the usual quiet-state setup profile, derive both generated setup
    runs for the concrete mtime effective address. The final facts are the
    exact aligned, unsplit virtual geometry used by the single-fragment read
    wrapper. The caller still supplies the profile invariants and related
    initial Sail/Hart states. *)
Theorem scalar_sail_board_bare_mtime_access_setup cfg h s mem rs (imm : mword 12) :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  bv_add (read_xreg h rs) (sext64 imm) = board_mtime_pa ->
  eff = PrivM ->
  R_hart h s ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  exists info_trace address_trace paging_trace,
    sail_run (sail_scalar_physical_effects cfg)
      (Sail.default_access_info (ST.Load ST.Data)) (s, mem)
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
      (s, mem) info_trace /\
    sail_run (sail_scalar_physical_effects cfg)
      (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm)
        (ST.Load ST.Data)
        {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
           ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} 8)
      (s, mem)
      (ST.Ext_DataAddr_OK (ST.Virtaddr board_mtime_pa))
      (s, mem) address_trace /\
    sail_run (sail_scalar_physical_effects cfg)
      (Sail.is_vmem_active (pmp_sail_priv eff))
      (s, mem)
      false
      (s, mem) paging_trace /\
    is_aligned board_mtime_pa W8 = true /\
    Sail.plat_misaligned_exception (ST.Load ST.Data) false = None /\
    Sail.split_on_page_boundary (Sail.bits_of_virtaddr (ST.Virtaddr board_mtime_pa)) 8 =
      ST.returnM (8, 0) /\
    (false && (0 >? 0))%bool = false.
Proof.
  intros cs eff Hva Hmachine Hrelated Hstatus Hpaging HS Hpmm.
  destruct (sail_scalar_access_setup_from_pmm_profile cfg h s
    mem
    false W8 rs imm Hrelated Hstatus Hpaging HS Hpmm)
    as (info_trace & address_trace & paging_trace & [Hinfo [Haddr Hpaging_run]]).
  fold cs eff in Hinfo, Haddr, Hpaging_run.
  cbn beta iota in Hinfo, Haddr, Hpaging_run.
  rewrite Hva in Haddr.
  assert (Hinact : translation_active cs eff = false) by (rewrite Hmachine; reflexivity).
  rewrite Hinact in Hpaging_run.
  exists info_trace, address_trace, paging_trace.
  repeat split; try assumption.
Qed.
