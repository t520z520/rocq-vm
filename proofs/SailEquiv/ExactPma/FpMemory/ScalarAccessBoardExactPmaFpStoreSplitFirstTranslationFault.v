(** * Virtual FP store fault on its first split translation *)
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
  ScalarAccessBoardExactPmaStoreSetupInversion ScalarAccessPointerMask
  ScalarAccessRawFpMemoryEncoding ScalarAccessFpLoadExecution ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardExactPmaObservedFpStoreFirstTranslationTrap.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_fp_store_split_first_translation_fault
    h s rom ram rs (src : freg_id) (fmt : FpWidth) (imm : bv 12)
    exc walk first :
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
  translation_active cs eff = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransFault exc) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  0 < first < width_bytes_Z w ->
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
    ST.returnM (first, width_bytes_Z w - first) ->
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
    Hstatus HS Hlegal Hcontrols Hpmm Hactive Hfault Hwalk Hfirst Hsplit.
  destruct (scalar_exact_board_fp_store_first_translation_fault
    h s rom ram rs src fmt imm exc walk Hhart Hcache Hpaging Hsatp Hstatus HS
    Hlegal Hcontrols Hpmm Hfault Hwalk
    (or_intror (ex_intro _ first (conj Hfirst Hsplit))))
    as (exception & fault_context & info_trace & address_trace & paging_trace & write_trace &
      Hinfo & Haddress & Hpaging_run & Hkind & Hcontext & Hstore & Hwrite & Hexplicit).
  rewrite Hcontext in Hexplicit.
  exists exception, (info_trace ++ (address_trace ++ write_trace)).
  split; [exact Hkind|]. split; [exact Hstore|].
  unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|].
  cbn beta. exact Hexplicit.
Qed.
