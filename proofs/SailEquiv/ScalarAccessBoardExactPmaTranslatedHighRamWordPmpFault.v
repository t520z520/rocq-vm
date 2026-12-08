(** * A PMP-denied translated RAM word contributes only its page walk *)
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
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamRange ScalarAccessSailPma.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_translated_high_ram_word_pmp_fault
    cs priv tlb tlb' mid high sys (va : vaddr) (pa : paddr) ai walk ttrans tfaultpage :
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
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) high = None ->
  R_pmp cs high ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_uniform_width pa 4 = W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = false ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 4 = true ->
  exists trace,
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, 4%nat)] walk
      (LoadFault ExcLoadAccessFault va tlb') /\
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) 4 (ST.Load ST.Data) ai false false false)
      (mid, mem) (Values.Err trap) (high, mem) trace.
Proof.
  intros eff mem trap Hpriv Hgva Hsource Htranslate Hpage Htable Hhtif Hpmp Hlegal Hwidth Hdeny Hrange.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; [reflexivity|apply Z.le_refl]).
  assert (Hlen : (1 <= 4 <= 8)%nat) by (clear; lia).
  destruct (scalar_exact_board_ram_range_permissions 0x80000000 high pa 4 false
    Hsize Hlen Hrange Htable) as (Hpma & _ & Hnowrap & Hclint & Hsig).
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    unfold sail_physical_byte_range in Hrange. apply bool_decide_eq_true_1 in Hrange.
    change (bv_unsigned pa < 72057594037927936).
    change (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0x100000000) in Hrange. clear - Hrange. lia. }
  assert (Hchecks : scalar_physical_checks cs eff AccLoad pa 4 pma_ram_attrs = [(pa, W4, false)]).
  { assert (Hnative : scalar_aligned_odd_range pa 4 = false).
    { unfold scalar_aligned_odd_range. cbn. now rewrite Bool.andb_false_r. }
    unfold scalar_physical_checks. rewrite Hnative, Hwidth.
    change ([(bv_add_Z pa 0, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 0) W4 AccLoad)] =
      [(pa, W4, false)]).
    now rewrite bv_add_Z_0, Hdeny. }
  assert (Hfirst : scalar_first_denied (scalar_physical_checks cs eff AccLoad pa 4 pma_ram_attrs) = Some pa)
    by now rewrite Hchecks.
  assert (Hchunks : scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa 4 pma_ram_attrs)
    [] (inr pa)) by (rewrite Hchecks; apply ScalarReadDenied).
  assert (Hregions : Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) high)).
  { rewrite Htable. exact (proj1 (scalar_exact_board_pma_tables_agree 0x80000000 Hsize)). }
  destruct (scalar_load_pmp_range_fault_agrees board cfg translate_addr_direct cs priv tlb tlb'
    high (sys_rom sys) (sys_ram sys) va pa pa 4 pma_ram_attrs walk []
    Hlen Hsource Hpma eq_refl Hfirst Hchunks Hregions Hpmp Hlegal Hvalid Hrange Hnowrap Hhtif Hclint Hsig)
    as (tread & Hranges & Hphysical).
  assert (Htarget : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. rewrite Z.sub_diag. apply bv_add_Z_0. }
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
