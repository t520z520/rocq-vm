(** * Turn an actual low-RAM/high-translation split-store route into FP execution *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus HartStateEquiv
  ScalarAccessBoardExactPmaFpSplitStoreHighTranslationFault
  ScalarAccessDirectTranslationCache PmpEquiv
  ScalarAccessBoardExactPmaReachableDataProfile
  Sv39EquivPmpScan
  ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslationReflect
  FenceEquiv
  ScalarAccessOrdinaryTrapHandler
  PCBridge
  ScalarAccessFpStoreExecution ScalarAccessFpLoadExecution ScalarAccessExecuteStore
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessBoardExactPmaFp64VirtualWriteFaultExecute
  ScalarAccessSourceRamTrace
  ScalarAccessVirtualEntry
  ScalarAccessSetupPmm ScalarAccessPointerMask ScalarAccessPaging
  ScalarAccessWriteBytes ScalarAccessVirtualWrite.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition raw_store_board := sail_rva20s64_board_config 0x80000000.
Local Definition raw_store_handle := sail_scalar_physical_effects raw_store_board.

(** This is the callback-side adapter for a real split store whose low fragment
    reaches RAM and whose high translation faults.  Its hypotheses are exactly
    the route facts recovered by the source-fetch classifier; no macro
    observation or generated trap observation is required. *)
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFp32VirtualWriteFaultExecute.

Theorem scalar_exact_board_raw_fp_ram_low_high_translation_execute_from_walks
    `{FloatOps} h entry fmt rs src (imm : bv 12) va first pa_low mid_tlb
    rom ram exc walk_low walk_high :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let w := scalar_fp_access_width fmt in
  let value := read_freg h src in
  let ram_after := mem_write_bytes ram pa_low
    (firstn (Z.to_nat first) (word_to_le_bytes w value)) in
  let txns := walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low
    (firstn (Z.to_nat first) (word_to_le_bytes w value))) ++ walk_high in
  let mem := mkSailPhysicalMemory rom ram in
  let mem_after := mkSailPhysicalMemory rom ram_after in
  R_hart h entry ->
  R_scalar_direct_translation_cache (hart_tlb h) entry ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff entry ->
  scalar_pmm_disabled entry eff ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry))
    (MachineWord.N_to_word 1 1) = true ->
  va = bv_add (read_xreg h rs) (sext64 imm) ->
  is_aligned va w = false ->
  0 < first < width_bytes_Z w ->
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) = ST.returnM (first, width_bytes_Z w - first) ->
  translation_active cs eff = true ->
  translate_addr_direct (board_to_platform_cfg raw_store_board 0) cs (hart_tlb h)
    priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
  bus_txns_step (ram_bus_step (vb_ram_base raw_store_board) (vb_ram_size raw_store_board))
    walk_low ram ram ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low
    (Z.to_nat first) pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base raw_store_board) (vb_ram_size raw_store_board)
    pa_low (Z.to_nat first) = true ->
  translate_addr_direct (board_to_platform_cfg raw_store_board 0) cs mid_tlb
    priv AccStore (@add_vec_int 64 va first) walk_high (TransFault exc) ->
  bus_txns_step (ram_bus_step (vb_ram_base raw_store_board) (vb_ram_size raw_store_board))
    walk_high ram_after ram_after ->
  exists body exception trace,
    R_hart (set_tlb h mid_tlb) body /\
    R_scalar_direct_translation_cache mid_tlb body /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
    scalar_address_exception exc exception /\
    store_scalar_using translate_addr_direct
      (board_to_platform_cfg raw_store_board 0) cs priv [] (hart_tlb h) va w
      (word_to_le_bytes w value) txns
      (StoreFault exc (@add_vec_int 64 va first) [] mid_tlb) /\
    bus_txns_step (ram_bus_step (vb_ram_base raw_store_board) (vb_ram_size raw_store_board))
      txns ram ram_after /\
    Forall scalar_ram_load_store_success txns /\
    sail_run raw_store_handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
      (entry, mem)
      (Sail.with_excinst_offset
        (ST.Trap (ST.register_lookup SailPostlude.sail_priv_reg body,
          scalar_address_exception_context exception (@add_vec_int 64 va first),
          sail_pc body)) (ST.Virtaddr va))
      (body, mem_after) trace.
Proof.
  intros cs priv eff w value ram_after txns mem mem_after Hentry Hcache Hpaging Hsatp
    Hlegal Hcontrols Hstatus Hprofile Hpmm HS Hva Halign Hfirst Hsplit Hactive
    Hlow Hwalk_low Hallow Hrange Hhigh Hwalk_high.
  destruct (scalar_exact_board_fp_split_store_high_fault_from_walks
    h mid_tlb entry rom ram va pa_low fmt first value exc walk_low walk_high
    Hentry Hcache Hpaging Hsatp Hlegal Hcontrols Halign Hfirst Hsplit Hactive
    Hlow Hwalk_low Hallow Hrange Hhigh Hwalk_high)
    as (mid & exception & t_write & Hmid & Hmid_cache & Hframe & Hkind & Hstore
      & Hdrain & Hbus & Hsafe & Hwrite).
  pose proof (scalar_paging_registers_from_hart h entry eff Hentry Hpaging Hsatp)
    as Hregisters.
  destruct (sail_scalar_access_setup_from_pmm_profile raw_store_board h entry mem
    true w rs imm Hentry Hstatus Hregisters HS Hpmm)
    as (t_info & t_addr & _ & Hinfo & Haddr & _).
  subst va.
  assert (Hno_extra : forall T (error : ST.exception) st,
      raw_store_handle T (SI.ExtraOutcome error) st = None).
  { intros T error [regs memory]. reflexivity. }
  set (error := ST.Trap (ST.register_lookup SailPostlude.sail_priv_reg mid,
    scalar_address_exception_context exception
      (@add_vec_int 64 (read_xreg h rs + sext64 imm)%bv first), sail_pc mid)).
  pose proof (sail_vmem_write_explicit_fault raw_store_handle Hno_extra
    (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
    {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
       ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
    (ST.Virtaddr (read_xreg h rs + sext64 imm)%bv)
    (scalar_store_payload w value) error
    (entry, mem) (entry, mem) (mid, mem_after) t_addr t_write Haddr Hwrite)
    as Hexplicit.
  assert (Hvirtual : sail_run raw_store_handle
    (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
      (scalar_store_payload w value) (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Err (Sail.with_excinst_offset error
      (ST.Virtaddr (read_xreg h rs + sext64 imm)%bv)))
    (mid, mem_after) (t_info ++ t_addr ++ t_write)).
  { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|].
    cbn beta. exact Hexplicit. }
  assert (Hexec : exists trace,
    sail_run raw_store_handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
      (entry, mem) (Sail.with_excinst_offset error (ST.Virtaddr (read_xreg h rs + sext64 imm)%bv))
      (mid, mem_after) trace).
  { destruct fmt.
    - eapply scalar_exact_board_fp32_execute_from_virtual_write_fault; eassumption.
    - eapply scalar_exact_board_fp64_execute_from_virtual_write_fault; eassumption. }
  destruct Hexec as [trace Hexecute].
  subst ram_after mem mem_after.
  exists mid, exception, trace.
  exact (conj Hmid (conj Hmid_cache (conj Hframe (conj Hkind
    (conj Hstore (conj Hbus (conj Hsafe Hexecute))))))).
Qed.
