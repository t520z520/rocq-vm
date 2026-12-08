(** * A PMP-denied aligned translated word contributes only its page walk *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge ScalarAccessTrapHandler Sv39EquivPmpScan
  ScalarAccessFaultAddress ScalarAccessVirtualRead ScalarAccessPmpLoadRangeFault
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses ScalarAccessSailPma ScalarAccessAlignedLoadPmpRun
  ScalarAccessDataPmaAccess ScalarAccessAlignedRange.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_translated_high_word_pmp_fault
    cs priv tlb tlb' mid high sys (va : vaddr) (pa : paddr) ai walk ttrans tfaultpage attrs :
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let trap := ST.Trap (ST.register_lookup sail_priv_reg high,
    scalar_fault_context true false va (Sail.zeros' 5), sail_pc high) in
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (mid, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (high, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (high, mem) true (high, mem) tfaultpage ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) high =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs high ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned pa W4 = true ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = false ->
  pma_check_range cfg pa 4 AccLoad false false = Some attrs ->
  exists trace,
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, 4%nat)] walk
      (LoadFault ExcLoadAccessFault va tlb') /\
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) 4 (ST.Load ST.Data) ai false false false)
      (mid, mem) (Values.Err trap) (high, mem) trace.
Proof.
  intros eff mem trap Hpriv Hgva Hsource Htranslate Hpage Htable Hpmp Hlegal Halign Hdeny Hpma.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; [reflexivity|apply Z.le_refl]).
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 high false pa 4
    Hsize Htable ltac:(split; [reflexivity | apply Z.lt_le_incl; reflexivity])) as (tpma & Hsail).
  pose proof Hpma as Hpma_concrete. unfold cfg, board in Hpma_concrete.
  cbv beta iota zeta in Hsail. rewrite Hpma_concrete in Hsail.
  assert (Hallow_sail : scalar_data_pma_allows high false pa 4) by (now exists tpma).
  destruct (sail_aligned_load_pmp_denied_from_board board (sys_rom sys) (sys_ram sys)
    cs high eff pa W4 Halign Hallow_sail Hpmp Hlegal Hdeny) as (tread & Hphysical).
  assert (Hchunks : scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa
    (width_bytes W4) attrs) [] (inr pa)).
  { rewrite ScalarAccessAlignedRange.scalar_aligned_checks_are_single by exact Halign.
    rewrite Hdeny. apply ScalarReadDenied. }
  assert (Htarget : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. rewrite Z.sub_diag. apply bv_add_Z_0. }
  assert (Hranges : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, 4%nat)] (walk ++ [])
    (LoadFault ExcLoadAccessFault (scalar_fault_address va pa pa) tlb')).
  { eapply ScalarReadRangesAccessFault with (pa := pa) (attrs := attrs).
    - exact Hsource.
    - exact Hpma.
    - now right.
    - exact Hchunks. }
  rewrite app_nil_r, Htarget in Hranges.
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa (high, mem) tfaultpage Hpage) as Haddress.
  rewrite Htarget in Haddress.
  assert (Hcontext : Sail.mem_exception_context (pmp_sail_fault AccLoad) va ai =
    scalar_fault_context true false va (Sail.zeros' 5)).
  { exact (scalar_fault_mem_context true false va ai Hgva). }
  assert (Htrap : exists tt', sail_run handle
    (Sail.memory_exception (pmp_sail_fault AccLoad) va ai) (high, mem) trap (high, mem) tt').
  { unfold Sail.memory_exception, Sail.trap, trap, sail_priv_reg, sail_pc.
    rewrite Hcontext.
    eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap as [ttrap Htrap].
  cbv zeta in Hphysical. fold eff mem in Hphysical.
  rewrite <- Hpriv in Htranslate, Hphysical.
  pose proof (sail_translate_and_read_scalar_physical_fault handle va pa pa 4 ai ST.PBMT_PMA tt
    (pmp_sail_fault AccLoad) va trap (mid, mem) (high, mem) (high, mem) (high, mem) (high, mem)
    ttrans tread tfaultpage ttrap Htranslate Hphysical Haddress Htrap) as Hrun.
  exists (ttrans ++ tread ++ tfaultpage ++ ttrap). exact (conj Hranges Hrun).
Qed.
