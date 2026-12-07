(** * Recover the actual physical LOAD phase from generated vmem_read error *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailScalarPhysicalBus HartStateEquiv PmpEquiv ScalarAccessPointerMask ScalarMstatusModePreservation
  ScalarPagingProfilePreservation SatpModePreservation ScalarAccessSetupPmm
  ScalarAccessVirtualReadErrorInversion ScalarAccessBoardExactPmaLoadSetupInversion
  MemComposition.

Open Scope Z_scope.

(** Inverting the generated virtual read identifies its actual address-phase
    error, with the computed access info and virtual address fixed by setup. *)
Theorem scalar_exact_board_load_error_has_generated_address_phase
    ram_size h s mem w rs (imm : mword 12) outcome final trace :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  R_hart h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  sail_run (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
    (Sail.vmem_read (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) false false false)
    (s, mem) (Values.Err outcome) final trace ->
  exists reported phase_final phase_trace t_info t_addr,
    sail_run (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data)
        ai false false false)
      (s, mem) (Values.Err reported) phase_final phase_trace /\
    outcome = Sail.with_excinst_offset reported (ST.Virtaddr va) /\
    trace = t_info ++ t_addr ++ phase_trace.
Proof.
  intros cs eff va ai Hhart Hpaging Hsatp Hstatus Hpmm Hranges Hrun.
  assert (Hno_extra : forall T (e : ST.exception) st,
      sail_scalar_physical_effects (sail_rva20s64_board_config ram_size)
        T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram']. reflexivity. }
  destruct (sail_vmem_read_error_inversion
    (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
    Hno_extra _ _ _ _ _ _ _ Hrun)
    as (actual_info & configured & t_info & Hinfo &
      [(address_error & t_addr & Haddr & _)
      | (actual_va & addressed & reported & t_addr & t_read & Haddr & Hread
          & Houtcome & Htrace)]).
  - destruct (sail_exact_board_load_setup_inversion ram_size h s mem w rs imm
      actual_info (ST.Ext_DataAddr_Error address_error) configured final t_info t_addr
      Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr) as (_ & _ & Himpossible & _).
    discriminate Himpossible.
  - destruct (sail_exact_board_load_setup_inversion ram_size h s mem w rs imm
      actual_info (ST.Ext_DataAddr_OK actual_va) configured addressed t_info t_addr
      Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr)
      as (Hai & Hconfigured & Haddress & Haddressed & _).
    subst actual_info configured.
    injection Haddress as Haddress_va. subst actual_va.
    subst addressed.
    exists reported, final, t_read, t_info, t_addr.
    repeat split; try assumption; reflexivity.
Qed.
