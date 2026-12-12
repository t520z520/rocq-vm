(** * Adapt a translated aligned SIG device rejection to exact load trapping *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  BoardMmioTrace ScalarAccessSourceBoardMacro ScalarAccessSetupPmm ScalarMstatusModePreservation
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan ScalarAccessPointerMask ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaDataWalkRouteTotal ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultPhysical
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource
  ScalarAccessBoardExactPmaBareLoadDenial ScalarAccessBareTranslation ScalarAccessFaultAddress
  ScalarAccessVirtualRead ScalarAccessSourceGeometry ScalarAccessTrapHandler
  ScalarAccessOrdinaryTrapHandler HartStateEquiv PmpEquiv PCBridge ClockBridge MemComposition
  ScalarAccessAlignedSource ScalarAccessDirectTranslationCache.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_bare_aligned_sig_load_device_fault_body
    h sys va w :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  is_aligned va w = true ->
  range_contains sail_sig_base sail_sig_size va w = true ->
  scalar_sig_load_register_rejected va w ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff va w AccLoad = true ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_load_access_fault_body sys h va va w tlb
    (fun data devices => data = [scalar_sig_load_rejected_txn va w] /\ devices = [scalar_sig_load_rejected_txn va w]).
Proof.
  intros cs priv tlb eff Halign Hrange Hreject Hbare Hallow
    Hpaging Hsatp Hlegal.
  intros body Hhart Hcache Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  set (mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)).
  set (handle := sail_scalar_physical_effects board).
  set (width := width_bytes_Z w).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  set (ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) va).
  set (outcome := ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body)).
  pose proof (scalar_paging_registers_from_hart h body eff Hhart Hpaging Hsatp) as Hprofile.
  pose proof (ScalarAccessAlignedSource.scalar_aligned_remainder va w Halign) as Hrem.
  destruct (scalar_exact_board_aligned_sig_load_read_device_fault_physical va w cs eff sys body
    Hreject Hrange Hrem Hhartid Hregions (R_hart_pmp _ _ Hhart) Hlegal Hallow)
    as (tread & Hread).
  destruct (sail_scalar_translate_bare board cs eff va (ST.Load ST.Data) body mem
    Hprofile Hbare eq_refl) as [ttrans Htrans].
  destruct (sail_scalar_is_vmem_active_board board mem cs eff body Hprofile) as [tpage Hpage].
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (body, mem) (translation_active cs eff) (body, mem) tpage) in Hpage.
  rewrite Hbare in Hpage.
  destruct (sail_bare_load_fragment_fault_address board body mem ai va va tpage Hpage)
    as [taddr Haddr].
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  assert (Hcontext : Sail.mem_exception_context (ST.E_Load_Access_Fault tt) va ai = ctx).
  { exact (scalar_fault_mem_context true false va ai Hgva). }
  assert (Herror : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_Load_Access_Fault tt) va ai)
    (body, mem) outcome (body, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, outcome, sail_priv_reg, sail_pc.
    rewrite Hcontext. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Herror as [ttrap Htrap].
  pose proof (sail_translate_and_read_scalar_physical_fault handle va va va width ai ST.PBMT_PMA tt
    (ST.E_Load_Access_Fault tt) va outcome (body, mem) (body, mem) (body, mem) (body, mem) (body, mem)
    ttrans tread taddr ttrap Htrans Hread Haddr Htrap) as Hfragment.
  destruct (sail_scalar_virtual_ranges_agree va false w) as (first & second & Hsplit & _).
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg body).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg reg) (body, mem) current (body, mem) pre).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as [pre Hpre].
  assert (Htranslate : translate_addr_direct cfg cs tlb priv AccLoad va [] (TransOk va tlb)).
  { now apply TransDirect_Bare. }
  pose proof (scalar_exact_board_translated_aligned_sig_load_device_fault_source va va w
    cs priv tlb tlb [] sys sys Halign Hrange Hreject Htranslate (BusTxns_Nil _ _)) as Hsource.
  cbv beta iota zeta in Hsource. unfold eff in Hallow. rewrite Hallow in Hsource.
  destruct Hsource as (Hload & Hbus & Hprojection).
  set (txn := scalar_sig_load_rejected_txn va w).
  exists body, [txn], [txn], (pre ++ tpage ++ (ttrans ++ tread ++ taddr ++ ttrap)).
  split; [split; reflexivity|]. split.
  - exact (sail_vmem_read_addr_single_fragment_fault handle
      ltac:(intros T e [regs memory]; reflexivity) (ST.Virtaddr va) w ai
      (body, mem) (body, mem) current false first second outcome pre tpage
      (ttrans ++ tread ++ taddr ++ ttrap) Hpre
      ltac:(apply MemComposition.memory_trigger_before_disabled)
      eq_refl Hsplit eq_refl Hpage Hfragment).
  - split; [exact Hload|]. split; [exact Hbus|]. split; [exact Hprojection|].
    replace (set_tlb h tlb) with h by (unfold tlb; destruct h; reflexivity).
    exact (conj Hhart (conj Hcache (fun _ _ => eq_refl))).
Qed.
