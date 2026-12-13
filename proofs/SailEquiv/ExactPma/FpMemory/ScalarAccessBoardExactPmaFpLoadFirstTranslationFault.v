(** * Replay a floating-point load whose first virtual fragment fails translation *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PCBridge IrqEquivTimerProfile ClockBridge PmpEquiv ScalarAccessPaging
  ScalarAccessPointerMask ScalarAccessDirectTranslationCache ScalarAccessBoardControls
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardTranslationProfile
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  Sv39EquivPmpScan ScalarAccessSetupPmm ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaLoadTranslationContext ScalarAccessVirtualTranslationFault
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowFault
  ScalarAccessAlignedVirtualLoad ScalarAccessVirtualEntry ScalarAccessOrdinaryTrapHandler SeqMacroOutcome.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_fp_load_first_translation_fault
    h s rom ram rs fmt (imm : bv 12) exc walk :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let paged := translation_active cs eff in
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  scalar_pmm_disabled s eff ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransFault exc) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  (scalar_virtual_ranges paged va w = [(va, width_bytes w)] \/
    (paged = true /\ exists first, 0 < first < width_bytes_Z w /\
      @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
        ST.returnM (first, width_bytes_Z w - first))) ->
  exists exception trace,
    scalar_address_exception exc exception /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk (LoadFault exc va tlb) /\
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (s, mem) (Values.Err (Sail.with_excinst_offset
        (ST.Trap (ST.register_lookup sail_priv_reg s, scalar_address_exception_context exception va, sail_pc s))
        (ST.Virtaddr va)))
      (s, mem) trace.
Proof.
  intros board cfg handle mem cs priv tlb eff w va paged Hhart Hcache Hpaging Hsatp
    Hstatus HS Hlegal Hcontrols Hpmm Hsource Hbus Hgeometry.
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (sail_scalar_access_setup_from_pmm_profile board h s mem false w rs imm
    Hhart Hstatus Hprofile HS Hpmm) as (t_info & t_addr & t_page & Hinfo & Haddr & Hpage).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) paged (s, mem) t_page) in Hpage.
  assert (Hbody : exists exception trace,
    scalar_address_exception exc exception /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk (LoadFault exc va tlb) /\
    sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w)
      (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s,
        scalar_address_exception_context exception va, sail_pc s))) (s, mem) trace).
  { destruct Hgeometry as [Hsingle | (Hpaged & first & Hfirst & Hsplit)].
    - destruct (scalar_exact_board_load_translation_fault_context h s rom ram va walk exc
        Hhart Hcache Hcontrols Hpaging Hsatp Hlegal Hsource Hbus)
        as (exception & t_walk & Hkind & Htranslate & _).
      pose proof (scalar_address_exception_outcome exc exception va Hkind) as Hlabel.
      destruct (scalar_virtual_load_translation_fault_agrees board cfg translate_addr_direct cs priv [] tlb
        s mem s mem va w ai walk exc (scalar_address_exception_context exception va) t_page t_walk
        (or_intror eq_refl) Hsingle Hsource Hlabel Hpage Htranslate)
        as (trace & Hload & _ & Hread).
      exists exception, trace. exact (conj Hkind (conj Hload Hread)).
    - rewrite Hpaged in Hpage.
      destruct (scalar_exact_board_two_fragment_load_low_translation_fault
        h s rom ram va w first ai exc walk t_page Hhart Hcache Hcontrols Hpaging Hsatp
        Hlegal Hfirst Hsplit Hpaged eq_refl Hpage Hsource Hbus)
        as (exception & pre & t_walk & t_trap & Hkind & _ & Hload & _ & _ & Hread).
      exists exception, (pre ++ t_page ++ (t_walk ++ t_trap)).
      exact (conj Hkind (conj Hload Hread)). }
  destruct Hbody as (exception & t_read & Hkind & Hload & Hread).
  exists exception, (t_info ++ (t_addr ++ t_read)).
  split; [exact Hkind|]. split; [exact Hload|].
  unfold Sail.vmem_read. eapply sail_run_bind with (v := ai); [exact Hinfo|].
  eapply sail_vmem_read_explicit_fault.
  - intros T e [regs physical]. reflexivity.
  - exact Haddr.
  - exact Hread.
Qed.
