(** * Bare misaligned W8 CLINT store faults *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailIrqUpdate SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan ClockBridge PCBridge
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessExecuteStore ScalarAccessOrdinaryTrapHandler ScalarAccessVirtualEntry
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNarrowSplitStoreClassify
  ScalarAccessBoardExactPmaClintWindowWidthCases ScalarAccessBoardExactPmaClintW8WordSplitRoute
  ScalarAccessBoardExactPmaClintW8PlusFourLoadSource ScalarAccessBoardExactPmaClintW8PlusFourStoreSource
  ScalarAccessFaultAddress ClintEquiv_Profile.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintSplitWindowVirtual
  ScalarAccessBoardExactPmaClintNarrowSplitPmpStoreVirtual
  ScalarAccessBoardExactPmaClintW8FirstPmpVirtual
  ScalarAccessBoardExactPmaClintW8SecondPmpWindowVirtual
  ScalarAccessBoardExactPmaClintW8FirstWordFaultVirtual
  ScalarAccessBoardExactPmaBareMisalignedClintTimerStoreFaultBody.

Theorem scalar_exact_board_bare_misaligned_clint_store_fault_body
    pa (source : word64) h sys :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  scalar_clint_window pa 8 ->
  is_aligned pa W8 = false ->
  translation_active cs eff = false ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists fault written,
    written = BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint written)
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig written) /\
    sys_sig written = sys_sig sys /\
    forall entry,
      R_hart h entry ->
      R_clint_hart_zero (sys_clint sys) entry ->
      R_scalar_direct_translation_cache tlb entry ->
      ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) entry =
        scalar_exact_board_pma_regions 0x80000000 ->
      ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
      exists body trace txns,
        store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8
          (word_to_le_bytes W8 source) txns (StoreFault ExcStoreAccessFault fault [] tlb) /\
        bus_txns_step bus txns sys written /\
        R_hart h body /\
        R_scalar_direct_translation_cache tlb body /\
        R_clint_hart_zero (sys_clint written) body /\
        (forall q, q <> r_mtime -> q <> r_mtimecmp ->
          ST.register_lookup q body = ST.register_lookup q entry) /\
        sail_run handle
          (Sail.vmem_write_addr (ST.Virtaddr pa) 8 (scalar_store_payload W8 source)
            (ST.Store ST.Data) ai false false false)
          (entry, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
            scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault, sail_pc body)))
          (body, mem) trace.
Proof.
  intros cs priv tlb eff mem ai Hwindow Halign Hbare Hpaging Hsatp Hlegal.
  assert (Hsys : sys = BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
    (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))
    by (destruct sys; reflexivity).
  assert (Hprofile : forall entry, R_hart h entry -> scalar_paging_registers cs eff entry).
  { intros entry Hhart. exact (scalar_paging_registers_from_hart h entry eff Hhart Hpaging Hsatp). }
  destruct (scalar_clint_window_misaligned_split_cases pa W8 Hwindow Halign)
    as [[chunk Hchunk] | [_ [Hrange Hsplit]]].
  - destruct (scalar_clint_narrow_split_store_pmp_cases pa W8 chunk cs eff)
      as [Hall | (denied & Hidx & Hdenied & Hbefore)].
    + exists pa, sys. split; [exact Hsys|]. split; [reflexivity|].
      intros entry Hhart Hclint Hcache Hpma Hid.
      destruct (scalar_exact_board_clint_split_window_virtual_store_fault
        pa W8 chunk source cs priv tlb sys entry Hchunk Hid (Hprofile entry Hhart)
        Hbare Hpma (R_hart_pmp _ _ Hhart) Hlegal Hall) as (tr & Hrun & Hsource & Hbus).
      exists entry, tr, [scalar_clint_window_store_fault_txn pa chunk source].
      exact (conj Hsource (conj Hbus (conj Hhart (conj Hcache (conj Hclint
        (conj (fun _ _ _ => eq_refl) Hrun)))))).
    + exists (bv_add_Z pa (Z.of_nat denied * width_bytes_Z chunk)), sys.
      split; [exact Hsys|]. split; [reflexivity|].
      intros entry Hhart Hclint Hcache Hpma Hid.
      destruct (scalar_exact_board_clint_narrow_split_virtual_store_pmp_fault
        pa W8 chunk denied source cs priv tlb sys entry Hchunk Hidx Hid (Hprofile entry Hhart)
        Hbare Hpma (R_hart_pmp _ _ Hhart) Hlegal Hbefore Hdenied) as (tr & Hrun & Hsource).
      exists entry, tr, []. split; [exact Hsource|]. split; [constructor|].
      exact (conj Hhart (conj Hcache (conj Hclint (conj (fun _ _ _ => eq_refl) Hrun)))).
  - destruct (pmp_check (csr_pmp cs) eff pa W4 AccStore) eqn:Hfirst.
    + destruct (pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore) eqn:Hsecond.
      * destruct (scalar_clint_w8_word_split_route pa Hrange Hsplit)
          as (_ & [(timer & -> & _) | (Hreject & _)]).
        -- exists (scalar_clint_w8_plus_four_fault_addr (Some timer)),
             (scalar_clint_w8_plus_four_store_sys (Some timer) sys source).
           split; [destruct timer; reflexivity|]. split; [destruct timer; reflexivity|].
           intros entry Hhart Hclint Hcache Hpma Hid.
           destruct (scalar_exact_board_bare_misaligned_clint_timer_store_fault_body
             timer source h sys entry Hpaging Hsatp Hbare Hlegal Hhart Hcache Hclint Hid Hpma Hfirst Hsecond)
             as (body & tr & Hsource & Hbus & Hrelated & Hcache' & Hclint' & Hframe & Hrun).
           exists body, tr, (scalar_clint_w8_plus_four_store_txns (Some timer) source).
           exact (conj Hsource (conj Hbus (conj Hrelated (conj Hcache' (conj Hclint'
             (conj Hframe Hrun)))))).
        -- exists pa, sys. split; [exact Hsys|]. split; [reflexivity|].
           intros entry Hhart Hclint Hcache Hpma Hid.
           destruct (scalar_exact_board_clint_w8_first_word_virtual_store_fault
             pa source cs priv tlb sys entry Hreject Hid (Hprofile entry Hhart)
             Hbare Hpma (R_hart_pmp _ _ Hhart) Hlegal Hfirst Hsecond)
             as (tr & Hrun & Hsource & Hbus).
           exists entry, tr, [scalar_clint_window_store_fault_txn pa W4 source].
           exact (conj Hsource (conj Hbus (conj Hhart (conj Hcache (conj Hclint
             (conj (fun _ _ _ => eq_refl) Hrun)))))).
      * exists (bv_add_Z pa 4), sys. split; [exact Hsys|]. split; [reflexivity|].
        intros entry Hhart Hclint Hcache Hpma Hid.
        destruct (scalar_exact_board_clint_w8_window_virtual_store_second_pmp_fault
          pa source cs priv tlb sys entry Hrange Halign Hsplit Hid (Hprofile entry Hhart)
          Hbare Hpma (R_hart_pmp _ _ Hhart) Hlegal Hfirst Hsecond)
          as (tr & Hrun & Hsource).
        exists entry, tr, []. split; [exact Hsource|]. split; [constructor|].
        exact (conj Hhart (conj Hcache (conj Hclint (conj (fun _ _ _ => eq_refl) Hrun)))).
    + exists pa, sys. split; [exact Hsys|]. split; [reflexivity|].
      intros entry Hhart Hclint Hcache Hpma Hid.
      destruct (scalar_exact_board_clint_w8_virtual_store_first_pmp_fault
        pa source cs priv tlb sys entry Hrange Hsplit (Hprofile entry Hhart)
        Hbare Hpma (R_hart_pmp _ _ Hhart) Hlegal Hfirst)
        as (tr & Hrun & Hsource).
      exists entry, tr, []. split; [exact Hsource|]. split; [constructor|].
      exact (conj Hhart (conj Hcache (conj Hclint (conj (fun _ _ _ => eq_refl) Hrun)))).
Qed.
