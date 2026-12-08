(** * Exhaustive PMP and device faults for narrow CLINT split stores *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan ScalarAccessExecuteStore ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintSplitWindowSource
  ScalarAccessBoardExactPmaClintSplitWindowPhysical
  ScalarAccessBoardExactPmaClintNarrowSplitPmpStorePhysical.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma scalar_split_store_permission_cases (allowed : nat -> bool) count :
  (forall i, (i < count)%nat -> allowed i = true) \/
  (exists denied, (denied < count)%nat /\ allowed denied = false /\
    forall i, (i < denied)%nat -> allowed i = true).
Proof.
  induction count as [|count IH].
  - left. intros i Hi. lia.
  - destruct IH as [Hprefix | (denied & Hidx & Hdeny & Hbefore)].
    + destruct (allowed count) eqn:Hlast.
      * left. intros i Hi. destruct (Nat.eq_dec i count) as [-> | Hne].
        -- exact Hlast.
        -- apply Hprefix. lia.
      * right. exists count. split; [lia|]. exact (conj Hlast Hprefix).
    + right. exists denied. split; [lia|]. exact (conj Hdeny Hbefore).
Qed.

Theorem scalar_clint_narrow_split_store_pmp_cases pa w chunk cs eff :
  let n := scalar_clint_window_split_count w chunk in
  let allowed := fun i =>
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (Z.of_nat i * width_bytes_Z chunk)) chunk AccStore in
  (forall i, 0 <= i < Z.of_nat n ->
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (i * width_bytes_Z chunk)) chunk AccStore = true) \/
  (exists denied, (denied < n)%nat /\ allowed denied = false /\
    forall i, (i < denied)%nat -> allowed i = true).
Proof.
  intros n allowed.
  destruct (scalar_split_store_permission_cases allowed n) as [Hall | Hdeny]; [left | now right].
  intros i Hi.
  pose proof (Hall (Z.to_nat i) ltac:(lia)) as Hpmp.
  unfold allowed in Hpmp. now rewrite Z2Nat.id in Hpmp by lia.
Qed.

Theorem scalar_exact_board_clint_narrow_split_store_fault_cases
    pa w chunk (source : word64) cs priv tlb sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  let announce := Sail.mem_write_ea (ST.Physaddr pa) (width_bytes_Z w) ps
    (ST.Store ST.Data) ST.PBMT_PMA false false false in
  let write := Sail.mem_write_value (ST.Physaddr pa) (width_bytes_Z w)
    (scalar_store_payload w source) ps (ST.Store ST.Data) ST.PBMT_PMA false false false in
  let allowed := fun i =>
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (Z.of_nat i * width_bytes_Z chunk)) chunk AccStore in
  scalar_clint_window_narrow_split pa w chunk ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ((forall i, (i < scalar_clint_window_split_count w chunk)%nat -> allowed i = true) /\
     exists tea twrite,
       let txn := scalar_clint_window_store_fault_txn pa chunk source in
       sail_run handle announce (s, mem) (Values.Ok tt) (s, mem) tea /\
       sail_run handle write (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt))
         (s, mem) twrite /\
       store_scalar_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w source)
         [txn] (StoreFault ExcStoreAccessFault pa [] tlb) /\
       bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys) \/
  (exists denied, (denied < scalar_clint_window_split_count w chunk)%nat /\
     allowed denied = false /\ (forall i, (i < denied)%nat -> allowed i = true) /\
     exists trace,
       let fault := bv_add_Z pa (Z.of_nat denied * width_bytes_Z chunk) in
       sail_run handle announce (s, mem) (Values.Err (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt))
         (s, mem) trace /\
       store_scalar_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w source)
         [] (StoreFault ExcStoreAccessFault fault [] tlb)).
Proof.
  intros mem eff ps announce write allowed Hscope Hhart Hbare Hregions Hpmp Hlegal.
  destruct (scalar_clint_narrow_split_store_pmp_cases pa w chunk cs eff)
    as [Hall | (denied & Hidx & Hdeny & Hbefore)].
  - left. split.
    + intros i Hi. unfold allowed. apply Hall. lia.
    + exact (scalar_exact_board_clint_split_window_checked_store_fault pa w chunk source cs priv tlb sys s
        Hscope Hhart Hbare Hregions Hpmp Hlegal Hall).
  - right. exists denied. split; [exact Hidx|]. split; [exact Hdeny|]. split; [exact Hbefore|].
    exact (scalar_exact_board_clint_narrow_split_store_pmp_fault pa w chunk denied source cs priv tlb sys s
      Hscope Hidx Hhart Hbare Hregions Hpmp Hlegal Hbefore Hdeny).
Qed.
