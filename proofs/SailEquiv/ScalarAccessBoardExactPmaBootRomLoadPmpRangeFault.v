(** * An exact-board boot ROM load stops at the first denied PMP chunk *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv MemComposition
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed ScalarAccessGeometry
  ScalarAccessSailPma ScalarAccessPmaRangeComposition ScalarAccessTranslatedRamRead
  ScalarAccessReadPmpFault ScalarAccessReadRam ScalarAccessWritePmpDeniedRun
  HartStateEquiv Sv39EquivPmpScan ScalarAccessReadBootRom
  ScalarAccessBoardExactPmaBootRomReadGuard.

Import ListNotations.
Open Scope Z_scope.

Local Definition bcfg := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg bcfg 0.

Theorem scalar_exact_board_boot_rom_load_pmp_range_fault_agrees translate cs priv tlb tlb' 
    s rom ram (va : vaddr) (pa fault : paddr) len walk reads :
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory rom ram in
  let state := (s, mem) in
  (1 <= len <= 8)%nat ->
  translate cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some pma_rom_attrs ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_rom_attrs) = Some fault ->
  scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa len pma_rom_attrs) reads (inr fault) ->
  Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s) ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  paddr_valid pa = true ->
  sail_physical_byte_range (vb_rom_base bcfg) (vb_rom_size bcfg) pa len = true ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists trace,
    scalar_read_ranges translate cfg cs priv [] tlb [(va, len)] (walk ++ reads)
      (LoadFault ExcLoadAccessFault (scalar_fault_address va pa fault) tlb') /\
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff) (ST.Physaddr pa)
        (Z.of_nat len) false false false)
      state (Values.Err (ST.Physaddr fault, pmp_sail_fault AccLoad)) state trace.
Proof.
  intros eff mem state Hlen Htrans Hpma Hdenied Hsource Hregions Hpmp Hlegal Hvalid
    Hrange Hnowrap Hhtif.
  assert (Hdenied_ram : scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = Some fault)
    by exact Hdenied.
  destruct (sail_scalar_ram_pmp_denied_from_source_checks bcfg rom cs s ram pa len pma_ram_attrs eff
    AccLoad fault Hpmp Hlegal Hlen eq_refl Hdenied_ram)
    as (more & chunk & denied & Hcount & Hchunkpos & Hsplit & Hindex & Hfault & Hprefix & tp & Hfail).
  assert (Hnonwrap : bv_unsigned pa + Z.of_nat len < 2 ^ 64) by exact Hnowrap.
  destruct (sail_scalar_pma_check_matches_source cfg s false pa (Z.of_nat len)
    Hregions ltac:(clear - Hlen; lia) Hnonwrap Hvalid) as [tpma Hpmarun].
  cbv zeta iota in Hpmarun. rewrite Hpma in Hpmarun.
  set (split := if Sail.is_aligned_paddr (ST.Physaddr pa) (Z.of_nat len)
    then ST.CannotSplit else ST.CanSplit).
  set (info := ST.Build_Phys_Mem_Access_Info split 0).
  assert (Hcheck : sail_run (sail_scalar_physical_effects bcfg)
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) (Z.of_nat len) false) state (Values.Ok info) state (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (v := Values.Ok info) (s1 := state) (tr1 := tpma) (tr2 := []).
    - apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical. exact Hpmarun.
    - constructor. }
  assert (Hsplit' : Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat len)
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (Z.of_nat (S more), Z.of_nat chunk)).
  { unfold info, split. cbn [ST.Phys_Mem_Access_Info_granule_size_exp ST.Phys_Mem_Access_Info_splittable].
    now rewrite scalar_split_from_pma_info. }
  set (count := Z.of_nat (S more)).
  set (n := Z.of_nat chunk).
  assert (Hwidth : count * n = Z.of_nat len).
  { unfold count, n. rewrite <- Nat2Z.inj_mul. now rewrite <- Hcount. }
  assert (Hchunk : (1 <= chunk <= 8)%nat).
  { unfold count, n in Hwidth. rewrite Nat2Z.inj_succ in Hwidth. clear - Hwidth Hchunkpos Hlen. nia. }
  set (piece := fun i => scalar_ram_read_payload rom (@add_vec_int 64 pa (i * n)) chunk).
  rewrite Hfault in Hfail.
  destruct (sail_checked_scalar_ram_read_first_pmp_fault (sail_scalar_physical_effects bcfg)
    ltac:(intros; destruct st; reflexivity) (Z.of_nat len) more n (pmp_sail_priv eff) ST.PBMT_PMA
    pa state info (tpma ++ []) denied (pmp_sail_fault AccLoad) tp piece Hindex Hcheck Hsplit' Hfail)
    as [trace Hrun].
  { intros i Hi.
    destruct (Hprefix i Hi) as [tcheck Hp].
    set (a := @add_vec_int 64 pa (i * n)).
    assert (Hoff : 0 <= i * n /\ i * n + n <= Z.of_nat len).
    { assert (Hn : 0 <= n) by (unfold n; lia).
      assert (Hi' : i + 1 <= count) by (unfold count; clear - Hi Hindex; lia).
      split; [clear - Hi Hn; nia|].
      rewrite <- Hwidth. clear - Hi' Hn. nia. }
    assert (Ha : bv_unsigned a = bv_unsigned pa + i * n).
    { unfold a. rewrite sail_scalar_address_offset, bv_add_Z_unsigned.
      apply bv_wrap_small. change (MachineWord.Z_idx 64) with 64%N.
      pose proof (bv_unsigned_in_range 64 pa) as Hpa.
      assert (Hn : 0 <= n) by (unfold n; lia).
      clear - Hpa Hoff Hnowrap Hn. lia. }
    change (@bv_unsigned 64%N a = bv_unsigned pa + i * n) in Ha.
    pose proof Hrange as Hbounds.
    unfold sail_physical_byte_range in Hbounds.
    apply bool_decide_eq_true_1 in Hbounds as [Hlo Hhi].
    change (0x1000 <= bv_unsigned pa) in Hlo.
    change (bv_unsigned pa + Z.of_nat len <= 0x2000) in Hhi.
    assert (Hbelow : @bv_unsigned 64%N a < 0x2000).
    { rewrite Ha.
      assert (Hn : 0 < n) by (unfold n; lia).
      clear - Hoff Hhi Hn. lia. }
    destruct (sail_exact_board_boot_rom_read_non_mmio s mem a n Hhtif Hbelow)
      as [tm Hmmio].
    assert (Hlocal : sail_physical_byte_range (vb_rom_base bcfg) (vb_rom_size bcfg) a chunk = true).
    { unfold sail_physical_byte_range. apply bool_decide_true.
      change (0x1000 <= @bv_unsigned 64%N a /\ @bv_unsigned 64%N a + n <= 0x2000).
      rewrite Ha. clear - Hoff Hlo Hhi. lia. }
    assert (Hnot_ram : sail_physical_byte_range (vb_ram_base bcfg) (vb_ram_size bcfg) a chunk = false).
    { unfold sail_physical_byte_range. apply bool_decide_eq_false_2.
      intros [Hram _]. change (0x80000000 <= @bv_unsigned 64%N a) in Hram.
      clear - Hram Hbelow. lia. }
    destruct (sail_read_scalar_boot_rom_from_bytes bcfg s mem a chunk Hchunk Hlocal Hnot_ram)
      as [tr Hread].
    exists tcheck, tm, tr. exact (conj Hp (conj Hmmio Hread)). }
  exists trace. split.
  - eapply ScalarReadRangesAccessFault; [exact Htrans | exact Hpma | now right | exact Hsource].
  - rewrite Hfault.
    replace trace with ((trace ++ []) ++ []) by now rewrite !app_nil_r.
    unfold Sail.mem_read, Sail.mem_read_priv_meta.
    eapply sail_run_bind with (tr1 := trace ++ []) (tr2 := []).
    + eapply sail_run_bind with (tr1 := trace) (tr2 := []); [exact Hrun | constructor].
    + constructor.
Qed.
