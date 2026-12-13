(** * Matched-fetch CLINT mtimecmp[0] LOAD composition *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import MachineWord Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro ScalarAccessAlignedRange
  ScalarAccessBoardMtimecmpRead ScalarAccessBoardClintMacroSchedule ClintEquiv_Profile
  BoardMmioTrace SeqMacroOutcome ScalarAccessSourceBoardMacro
  ScalarAccessDeviceLoadMacro ScalarAccessBoardBoundary.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_board_mtimecmp0_addr : paddr := Z_to_bv 64 0x02004000.

(** The source chunk uses the actual CLINT compare value and the singleton
    aligned W8 IO rule. Its transaction can be appended after any matched
    RAM fetch or page-walk prefix. *)
Theorem scalar_bare_mtimecmp0_load_chunk translate cfg cs priv tlb st
    (walk : list BusTxn) attrs :
  translate cfg cs tlb priv AccLoad scalar_board_mtimecmp0_addr walk
    (TransOk scalar_board_mtimecmp0_addr tlb) ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad)
    scalar_board_mtimecmp0_addr W8 AccLoad = true ->
  pma_check_access cfg scalar_board_mtimecmp0_addr W8 AccLoad false false = Some attrs ->
  pma_mem_type attrs = IOMemory ->
  is_aligned scalar_board_mtimecmp0_addr W8 = true ->
  load_scalar_using translate cfg cs priv [] tlb scalar_board_mtimecmp0_addr W8
    (walk ++ [(BusLoad scalar_board_mtimecmp0_addr W8 RData,
      BusOk (clint_get_mtimecmp st 0))])
    (LoadOk (word_to_le_bytes W8 (clint_get_mtimecmp st 0)) tlb).
Proof.
  intros Htranslate Hpmp Hpma Hio Haligned.
  unfold load_scalar_using.
  rewrite Haligned, andb_false_r.
  assert (Hsplit : split_access_chunks scalar_board_mtimecmp0_addr W8 =
    [(scalar_board_mtimecmp0_addr, W8)]).
  { unfold split_access_chunks, scalar_board_mtimecmp0_addr. vm_compute. reflexivity. }
  rewrite Hsplit.
  change (load_chunks_using translate cfg cs priv [] tlb
    [(scalar_board_mtimecmp0_addr, W8)]
    (walk ++ [(BusLoad scalar_board_mtimecmp0_addr W8 RData,
      BusOk (clint_get_mtimecmp st 0))])
    (LoadOk (word_to_le_bytes W8 (clint_get_mtimecmp st 0)) tlb)).
  rewrite <- (app_nil_r (walk ++ [(BusLoad scalar_board_mtimecmp0_addr W8 RData,
    BusOk (clint_get_mtimecmp st 0))])).
  rewrite <- (app_nil_r (word_to_le_bytes W8 (clint_get_mtimecmp st 0))).
  eapply LoadChunks_Step with (txns1 := walk ++
      [(BusLoad scalar_board_mtimecmp0_addr W8 RData, BusOk (clint_get_mtimecmp st 0))])
    (txns2 := []) (bs1 := word_to_le_bytes W8 (clint_get_mtimecmp st 0))
    (tlb1 := tlb) (res2 := LoadOk [] tlb).
  - eapply LoadChunk_IoOk with (pa := scalar_board_mtimecmp0_addr) (attrs := attrs)
      (rdata := clint_get_mtimecmp st 0); eassumption || reflexivity.
  - constructor.
Qed.

(** Append the concrete CLINT route after a matched fetch prefix, and expose
    the exact one-transaction MMIO projection. *)
Theorem scalar_sail_board_mtimecmp0_fetch_route ram_size sys s fetch_bus :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  Forall (fun txn => req_in_range 0x80000000 ram_size (fst txn) = true) fetch_bus ->
  bus_txns_step
    (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
    fetch_bus sys sys ->
  bus_txns_step
    (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
    (fetch_bus ++ [(BusLoad scalar_board_mtimecmp0_addr W8 RData,
      BusOk (clint_get_mtimecmp (sys_clint sys) 0))]) sys sys /\
  board_mmio_trace (sail_rva20s64_board_config ram_size)
    (fetch_bus ++ [(BusLoad scalar_board_mtimecmp0_addr W8 RData,
      BusOk (clint_get_mtimecmp (sys_clint sys) 0))]) =
    [(BusLoad scalar_board_mtimecmp0_addr W8 RData,
      BusOk (clint_get_mtimecmp (sys_clint sys) 0))].
Proof.
  intros Hhart Hclint Hram Hroute.
  unfold scalar_board_mtimecmp0_addr.
  exact (scalar_sail_board_mtimecmp0_route_append ram_size sys s fetch_bus
    Hhart Hclint Hram Hroute).
Qed.

(** The full clocked boundary wrapper consumes the generated matched-fetch
    macro and packages its exact CLINT event with the source board schedule. *)
Theorem scalar_sail_board_mtimecmp0_macro_schedule `{FloatOps}
    ram_size sys h h_final s irqs fetch_bus :
  sys_harts sys !! 0%nat = Some h ->
  hart_sbuf h_final = [] ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  Forall (fun txn => req_in_range 0x80000000 ram_size (fst txn) = true) fetch_bus ->
  bus_txns_step
    (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
    fetch_bus sys sys ->
  hart_labeled_macro_step translate_addr_direct
    (board_to_platform_cfg (sail_rva20s64_board_config ram_size) 0)
    irqs (clint_mtime (sys_clint sys))
    (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0)) h sys
    (mkHartMacroObservation HRetired
      (fetch_bus ++ [(BusLoad scalar_board_mtimecmp0_addr W8 RData,
        BusOk (clint_get_mtimecmp (sys_clint sys) 0))])) h_final sys ->
  board_hart_step (sail_rva20s64_board_config ram_size) 0%nat sys h
    (HBus (fetch_bus ++ [(BusLoad scalar_board_mtimecmp0_addr W8 RData,
      BusOk (clint_get_mtimecmp (sys_clint sys) 0))])) h_final ->
  hart_labeled_macro_step translate_addr_direct
    (board_to_platform_cfg (sail_rva20s64_board_config ram_size) 0)
    irqs (clint_mtime (sys_clint sys))
    (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0)) h sys
    (mkHartMacroObservation HRetired
      (fetch_bus ++ [(BusLoad scalar_board_mtimecmp0_addr W8 RData,
        BusOk (clint_get_mtimecmp (sys_clint sys) 0))])) h_final sys /\
  bus_txns_step
    (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
    (fetch_bus ++ [(BusLoad scalar_board_mtimecmp0_addr W8 RData,
      BusOk (clint_get_mtimecmp (sys_clint sys) 0))]) sys sys /\
  board_mmio_trace (sail_rva20s64_board_config ram_size)
    (fetch_bus ++ [(BusLoad scalar_board_mtimecmp0_addr W8 RData,
      BusOk (clint_get_mtimecmp (sys_clint sys) 0))]) =
    [(BusLoad scalar_board_mtimecmp0_addr W8 RData,
      BusOk (clint_get_mtimecmp (sys_clint sys) 0))] /\
  clos_refl_trans SysState
    (fun before after => sys_step (sail_rva20s64_board_config ram_size)
      before EvSilent after)
    sys (scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys))).
Proof.
  intros Hhart Hempty Hmhart Hclint Hprefix Hroute Hmacro Hstep.
  destruct (scalar_sail_board_mtimecmp0_fetch_route ram_size sys s fetch_bus
      Hmhart Hclint Hprefix Hroute) as [Hbus Hprojection].
  repeat split; try assumption.
  eapply scalar_sail_board_clint_load_macro_schedule; eassumption.
Qed.
