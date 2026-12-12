(** * Routed CLINT-low/RAM-high callback for a compressed C.FSD execution *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv ScalarAccessSourceBoardMacro ScalarAccessPointerMask
  ScalarAccessDirectTranslationCache ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation ClintEquiv_Profile ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighRamFromWalk
  ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaTranslationReflect Sv39EquivPmpScan ScalarAccessBoardMisaProfile MachineRegisterEquiv ScalarAccessBoardExactPmaFpClintSplitStoreExecuteRoute ScalarAccessSetupPmm ScalarAccessFpStoreExecution ScalarAccessVirtualEntry PmpEquiv.
From RocqVMProofs.SailEquiv Require Import SailBoardInputs SigEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition sail_tlb_reg := ST.R_vector_64_option_TLB_Entry ST.tlb.
Local Definition r_msip : ST.register := ST.R_bitvector_32 ST.msip.
Local Definition r_mtimecmp : ST.register := ST.R_bitvector_64 ST.mtimecmp.
Local Definition r_mtime : ST.register := ST.R_bitvector_64 ST.mtime.

(** The callback replays both page walks and the two physical fragments, then
    supplies the exact successful C.FSD execute run expected by the observer. *)
Theorem scalar_exact_board_fp64_clint_low_ram_high_execute_callback `{FloatOps}
    h sys entry (rs1 : reg_id) (src : freg_id) (imm : bv 12)
    va pa pa_high second walk_low walk_high tlb_mid tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let high_va := fst second in
  let high_bytes := skipn 4 (word_to_le_bytes W8 (read_freg h src)) in
  let ram' := mem_write_bytes (sys_ram sys) pa_high high_bytes in
  va = bv_add (read_xreg h rs1) (sext64 imm) ->
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa tlb_mid) ->
  scalar_uniform_width pa 4%nat = W4 ->
  scalar_clint_window pa 4 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  translate_addr_direct cfg cs tlb_mid priv AccStore high_va walk_high
    (TransOk pa_high tlb') ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high 4 pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high 4 = true ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk_low (sys_ram sys) (sys_ram sys) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk_high (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  R_hart h entry ->
  R_clint_hart_zero (sys_clint sys) entry ->
  R_scalar_direct_translation_cache tlb entry ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled entry eff ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry)) ('b"1") = true ->
  exists written high trace,
    sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs1 src))
      (entry, mem) Sail.RETIRE_SUCCESS (high, mkSailPhysicalMemory (sys_rom sys) ram') trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
      (word_to_le_bytes W8 (read_freg h src)) (walk_low ++
        [(BusStore pa W4 (le_bytes_to_word64 (firstn 4 (word_to_le_bytes W8 (read_freg h src)))),
          BusOk (Z_to_bv 64 0))] ++ walk_high)
      (StoreOk (sbuf_enqueue_bytes_aux pa_high high_bytes) tlb') /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      (walk_low ++ [(BusStore pa W4
        (le_bytes_to_word64 (firstn 4 (word_to_le_bytes W8 (read_freg h src)))),
        BusOk (Z_to_bv 64 0))] ++ walk_high) sys written /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_high high_bytes))
      (sys_ram sys) ram' /\
    R_hart (set_tlb h tlb') high /\
    R_scalar_direct_translation_cache tlb' high /\
    R_clint_hart_zero (sys_clint written) high /\
    (forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
      ST.register_lookup r high = ST.register_lookup r entry) /\
    written = ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_written
      sys (le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes W8 (read_freg h src))))).
Proof.
  intros cs priv tlb eff mem high_va high_bytes ram' Hva Halign Hactive Hplan
    Hlow Hwidth Hwindow Haccept Hallow Hhigh Hallow_high Hrange_high Hram_low
    Hram_high Hsingle Hhart Hclint Hcache Hpaging Hsatp Hstatus Hpmm Hcontrols
    Hid Hlegal HMisa.
  destruct (scalar_exact_board_clint_translated_first_store_ram_high_from_walks
      h sys entry va pa pa_high second walk_low walk_high tlb_mid tlb'
      (read_freg h src) Halign Hactive Hplan Hlow Hwidth Hwindow Haccept Hallow
      Hhigh Hallow_high Hrange_high Hram_low Hram_high Hsingle Hhart Hclint Hcache
      Hpaging Hsatp Hcontrols Hid Hlegal)
    as (translated & mid & high & ttrans_low & ttrans_high & trace_write
      & Htrans_low & Htrans_high & Hptw_low & Hptw_high & Hwrite & Hstore & Hroute
      & Hdrain & Htimer & Hmmio & Hhart' & Hcache' & Hclint' & Hframe).
  set (written := ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_written
    sys (le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes W8 (read_freg h src)))))).
  pose proof (scalar_paging_registers_from_hart h entry eff Hhart Hpaging Hsatp)
    as Hprofile.
  destruct (sail_scalar_access_setup_from_pmm_profile board h entry mem true W8 rs1 imm
      Hhart Hstatus Hprofile HMisa Hpmm)
    as (t_info & t_addr & t_page & Hinfo & Haddress & Hpage).
  unfold handle in Hinfo, Haddress, Hwrite.
  assert (Hno_extra : forall T (error : ST.exception) st,
      handle T (SI.ExtraOutcome error) st = None).
  { intros T error [regs physical]. reflexivity. }
  assert (Haddress' : sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm)
      (ST.Store ST.Data)
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
      (width_bytes_Z W8))
    (entry, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (entry, mem) t_addr).
  { rewrite Hva. exact Haddress. }
  pose proof (sail_vmem_write_explicit_success handle Hno_extra
      (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) 8
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
      (ST.Virtaddr va) (ScalarAccessExecuteStore.scalar_store_payload W8 (read_freg h src))
      (entry, mem) (entry, mem) (high, mkSailPhysicalMemory (sys_rom sys) ram')
      t_addr trace_write Haddress' Hwrite) as Hexplicit.
  assert (Hvirtual : sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) 8
      (ScalarAccessExecuteStore.scalar_store_payload W8 (read_freg h src))
      (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Ok true) (high, mkSailPhysicalMemory (sys_rom sys) ram')
    (t_info ++ t_addr ++ trace_write)).
  { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|].
    cbn beta. exact Hexplicit. }
  destruct (fp64_execute_from_virtual_write_success h entry mem high
      (mkSailPhysicalMemory (sys_rom sys) ram') rs1 src imm
      (t_info ++ t_addr ++ trace_write) Hhart Hvirtual) as (texec & Hexec).
  exists written, high, texec.
  split; [exact Hexec|].
  split; [exact Hstore|].
  split; [exact Hroute|].
  split; [exact Hdrain|].
  split; [exact Hhart'|].
  split; [exact Hcache'|].
  split; [exact Hclint'|].
  split; [exact Hframe|].
  reflexivity.
Qed.

(** The CLINT-low route updates only CLINT state.  The signal-register part
    of the device relation therefore transfers by the register frame from the
    physical callback. *)
Lemma scalar_exact_board_clint_store_devices_frame sys written entry high :
  sys_sig written = sys_sig sys ->
  R_sail_board_devices sys entry ->
  R_clint_hart_zero (sys_clint written) high ->
  (forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
      ST.register_lookup r high = ST.register_lookup r entry) ->
  R_sail_board_devices written high.
Proof.
  intros Hsig [Hclint Hsignals] Hclint' Hframe.
  constructor; [exact Hclint'|].
  unfold R_sail_sig in *.
  rewrite Hsig. destruct Hsignals as [Hmsip [Hmeip [Hseip Hssip]]].
  repeat split;
    try (rewrite Hframe by discriminate); assumption.
Qed.
