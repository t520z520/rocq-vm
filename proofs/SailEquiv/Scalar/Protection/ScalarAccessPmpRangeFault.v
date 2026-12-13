(** * A first scalar PMP denial stops before any data store *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv MemComposition
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed ScalarAccessGeometry
  ScalarAccessSailPma ScalarAccessPmaRangeComposition ScalarAccessTranslatedRamRead
  ScalarAccessWritePmpFault ScalarAccessWriteRam ScalarAccessWritePmpDeniedRun
  HartStateEquiv Sv39EquivPmpScan.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_store_pmp_range_fault_from_runs bcfg cfg translate cs priv tlb tlb'
    s rom ram (va : vaddr) (pa fault : paddr) len attrs bytes walk more chunk denied :
  let eff := effective_priv cs priv AccStore in
  let sail_priv := pmp_sail_priv eff in
  let mem := mkSailPhysicalMemory rom ram in
  let count := Z.of_nat (S more) in
  let n := Z.of_nat chunk in
  let state := (s, mem) in
  (1 <= len <= 8)%nat ->
  (len = S more * chunk)%nat ->
  (1 <= chunk)%nat ->
  0 <= denied < count ->
  fault = @add_vec_int 64 pa (denied * n) ->
  translate cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len attrs) = Some fault ->
  Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s) ->
  paddr_valid pa = true ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa ->
  Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat len) 0 ST.CanSplit = ST.returnM (count, n) ->
  (forall i, 0 <= i < denied -> exists trace,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.pmpCheck (ST.Physaddr (@add_vec_int 64 pa (i * n))) n (ST.Store ST.Data) sail_priv)
      state None state trace) ->
  (exists trace, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmpCheck (ST.Physaddr fault) n (ST.Store ST.Data) sail_priv)
    state (Some (pmp_sail_fault AccStore)) state trace) ->
  exists trace,
    scalar_write_ranges translate cfg cs priv [] tlb [(va, len)] bytes walk
      (StoreFault ExcStoreAccessFault (scalar_fault_address va pa fault) [] tlb') /\
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.mem_write_ea (ST.Physaddr pa) (Z.of_nat len) sail_priv (ST.Store ST.Data) ST.PBMT_PMA
        false false false)
      state (Values.Err (ST.Physaddr fault, pmp_sail_fault AccStore)) state trace.
Proof.
  intros eff sail_priv mem count n state Hlen Hcount Hpositive Hindex Hfault Htrans Hpma
    Hdenied Hregions Hvalid Hnowrap Hhtif Hclint Hsig Hsplit Hprefix Hfail.
  assert (Hnonwrap : bv_unsigned pa + Z.of_nat len < 2 ^ 64) by exact Hnowrap.
  destruct (sail_scalar_pma_check_matches_source cfg s true pa (Z.of_nat len)
    Hregions ltac:(lia) Hnonwrap Hvalid) as [tpma Hpmarun].
  cbv zeta iota in Hpmarun. rewrite Hpma in Hpmarun.
  set (split := if Sail.is_aligned_paddr (ST.Physaddr pa) (Z.of_nat len)
    then ST.CannotSplit else ST.CanSplit).
  set (info := ST.Build_Phys_Mem_Access_Info split 0).
  assert (Hcheck : sail_run (sail_scalar_physical_effects bcfg)
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA sail_priv
      (ST.Physaddr pa) (Z.of_nat len) false) state (Values.Ok info) state (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (v := Values.Ok info) (s1 := state) (tr1 := tpma) (tr2 := []).
    - apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical. exact Hpmarun.
    - constructor. }
  assert (Hsplit' : Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat len)
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (count, n)).
  { unfold info, split. cbn [ST.Phys_Mem_Access_Info_granule_size_exp ST.Phys_Mem_Access_Info_splittable].
    now rewrite scalar_split_from_pma_info. }
  assert (Hwidth : count * n = Z.of_nat len).
  { unfold count, n. rewrite <- Nat2Z.inj_mul. now rewrite <- Hcount. }
  assert (Hchunk : (1 <= chunk <= 8)%nat).
  { unfold count, n in Hwidth. rewrite Nat2Z.inj_succ in Hwidth. nia. }
  destruct Hfail as [tf Hfail]. rewrite Hfault in Hfail.
  destruct (sail_scalar_ram_announce_first_pmp_fault (sail_scalar_physical_effects bcfg)
    ltac:(intros; destruct st; reflexivity) (Z.of_nat len) more n sail_priv ST.PBMT_PMA
    pa state info (tpma ++ []) denied (pmp_sail_fault AccStore) tf Hindex Hcheck Hsplit' Hfail)
    as [trace Hrun].
  { intros i Hi.
    destruct (Hprefix i Hi) as [tp Hp].
    set (a := @add_vec_int 64 pa (i * n)).
    assert (Ha : bv_unsigned a = bv_unsigned pa + i * n).
    { unfold a. rewrite sail_scalar_address_offset, bv_add_Z_unsigned.
      apply bv_wrap_small. change (MachineWord.Z_idx 64) with 64%N.
      pose proof (bv_unsigned_in_range 64 pa). nia. }
    change (@bv_unsigned 64%N a = bv_unsigned pa + i * n) in Ha.
    destruct (sail_within_mmio_writable_non_mmio_width (vb_ram_base bcfg) (vb_ram_size bcfg)
      s ram a n ltac:(unfold n; lia) Hhtif ltac:(rewrite Ha; nia) ltac:(rewrite Ha; nia))
      as [tm Hmmio].
    pose proof (sail_announce_scalar_ram_write bcfg s mem a chunk Hchunk) as Hannounce.
    exists tp, tm, [SI.IEvent (SI.MemAddressAnnounce (scalar_ram_write_request a chunk)) tt].
    split; [exact Hp | split; [|exact Hannounce]].
    eapply ram_read_run_embeds_into_scalar_board with (sr := (s, ram)) (sr' := (s, ram)).
    exact Hmmio. }
  exists trace. split.
  - eapply ScalarWriteRangesPmpFault; eassumption.
  - rewrite Hfault. exact Hrun.
Qed.

Theorem scalar_store_pmp_range_fault_agrees bcfg cfg translate cs priv tlb tlb'
    s rom ram (va : vaddr) (pa fault : paddr) len attrs bytes walk :
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory rom ram in
  (1 <= len <= 8)%nat ->
  translate cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len attrs) = Some fault ->
  Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s) ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  paddr_valid pa = true ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa ->
  exists trace,
    scalar_write_ranges translate cfg cs priv [] tlb [(va, len)] bytes walk
      (StoreFault ExcStoreAccessFault (scalar_fault_address va pa fault) [] tlb') /\
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.mem_write_ea (ST.Physaddr pa) (Z.of_nat len) (pmp_sail_priv eff) (ST.Store ST.Data)
        ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr fault, pmp_sail_fault AccStore)) (s, mem) trace.
Proof.
  intros eff mem Hlen Htrans Hpma Hram Hdenied Hregions Hpmp Hlegal Hvalid Hnowrap Hhtif Hclint Hsig.
  destruct (sail_scalar_ram_store_pmp_denied_from_source_checks bcfg rom cs s ram pa len attrs eff fault
    Hpmp Hlegal Hlen Hram Hdenied)
    as (more & chunk & denied & Hcount & Hchunk & Hsplit & Hindex & Hfault & Hprefix & Hfail).
  eapply scalar_store_pmp_range_fault_from_runs; eassumption.
Qed.
