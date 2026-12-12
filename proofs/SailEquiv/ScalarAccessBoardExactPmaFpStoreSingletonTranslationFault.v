(** * Virtual FP store fault on its only translation *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv ClockBridge PCBridge ScalarAccessPaging
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaStoreTranslationContext ScalarAccessVirtualTranslationFault
  ScalarAccessVirtualSplitStoreLowFault ScalarAccessSetupPmm ScalarAccessVirtualEntry
  ScalarAccessOrdinaryTrapHandler ScalarAccessStoreMacro ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaStoreSetupInversion
  ScalarAccessPointerMask ScalarAccessRawFpMemoryEncoding ScalarAccessFpLoadExecution
  ScalarAccessSourceTranslationDeterminism.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_fp_store_singleton_translation_fault
    h s rom ram rs (src : freg_id) (fmt : FpWidth) (imm : bv 12) exc walk :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg s))
    (MachineWord.N_to_word 1 1) = true ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  scalar_pmm_disabled s eff ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransFault exc) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  exists exception trace,
    scalar_address_exception exc exception /\
    store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w
      (word_to_le_bytes w (read_freg h src)) walk (StoreFault exc va [] (hart_tlb h)) /\
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm)
        (width_bytes_Z w) (scalar_store_payload w (read_freg h src))
        (ST.Store ST.Data) false false false)
      (s, mem) (Values.Err (Sail.with_excinst_offset
        (ST.Trap (ST.register_lookup sail_priv_reg s,
          scalar_address_exception_context exception va, sail_pc s)) (ST.Virtaddr va)))
      (s, mem) trace.
Proof.
  intros board cfg handle cs priv eff w va mem Hhart Hcache Hpaging Hsatp
    Hstatus HS Hlegal Hcontrols Hpmm Hfault Hwalk Hranges.
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hregisters.
  destruct (sail_scalar_access_setup_from_pmm_profile board h s mem true w rs imm
    Hhart Hstatus Hregisters HS Hpmm)
    as (info_trace & address_trace & paging_trace & Hinfo & Haddress & Hpaging_run).
  destruct (scalar_exact_board_store_translation_fault_context h s rom ram va walk exc
    Hhart Hcache Hcontrols Hpaging Hsatp Hlegal Hfault Hwalk)
    as (exception & context_trace & Hkind & Htranslate & Hptw).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs memory]. reflexivity. }
  destruct (scalar_virtual_store_translation_fault_agrees board cfg translate_addr_direct
      cs priv [] (hart_tlb h) s mem s mem va w
      (scalar_store_payload w (read_freg h src)) ai
      (word_to_le_bytes w (read_freg h src)) walk exc
      (scalar_address_exception_context exception va) paging_trace context_trace
      ltac:(right; reflexivity) Hranges Hfault
      (scalar_address_exception_outcome exc exception va Hkind)
      Hpaging_run Htranslate) as (write_trace & Hstore & Houtcome & Hwrite).
  pose proof (sail_vmem_write_explicit_fault handle Hno_extra
    (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w) ai (ST.Virtaddr va)
    (scalar_store_payload w (read_freg h src))
    (ST.Trap (ST.register_lookup sail_priv_reg s,
      scalar_address_exception_context exception va, sail_pc s))
    (s, mem) (s, mem) (s, mem) address_trace write_trace Haddress Hwrite) as Hexplicit.
  exists exception, (info_trace ++ (address_trace ++ write_trace)).
  split; [exact Hkind|]. split; [exact Hstore|].
  unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|].
  cbn beta. exact Hexplicit.
Qed.
