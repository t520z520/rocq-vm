(** * Paired translated scalar RAM ranges *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamChunks SailPhysicalBus
  SailScalarPhysicalBus SailScalarPhysicalBusEmbed ScalarAccessReadRam ScalarAccessCheckedRamRead
  ScalarAccessReadRangeSource ScalarAccessReadPmp ScalarAccessSailPma ScalarAccessPmaRangeComposition
  ScalarAccessSourceGeometry ScalarAccessGeometry MemComposition HartStateEquiv PmpEquiv Sv39EquivPmpScan.

From RocqVMProofs.SailEquiv Require Import ScalarAccessDataPmaAccess.

Import ListNotations.
Open Scope Z_scope.

Lemma sail_mem_read_from_checked_scalar {S} (handle : effect_handler_on S)
    (pa : paddr) width priv pbmt state (value : mword (8 * width)) trace :
  sail_run handle
    (Sail.checked_mem_read (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) width
      false false false false)
    state (Values.Ok (value, tt)) state trace ->
  sail_run handle
    (Sail.mem_read (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) width false false false)
    state (Values.Ok value) state trace.
Proof.
  intro Hread.
  replace trace with ((trace ++ []) ++ []) by now rewrite !app_nil_r.
  unfold Sail.mem_read, Sail.mem_read_priv_meta.
  cbn beta iota zeta.
  eapply sail_run_bind with (tr1 := trace ++ []) (tr2 := []).
  - eapply sail_run_bind with (tr1 := trace) (tr2 := []); [exact Hread | constructor].
  - constructor.
Qed.

Theorem sail_translate_and_read_scalar_ram cfg s s' mem (va : vaddr) (pa : paddr)
    (len more chunk : nat) ai pbmt meta ttranslate info tpma :
  let priv := ST.AccessInfo_eff_privilege ai in
  let addr := ST.Virtaddr va in
  let handle := sail_scalar_physical_effects cfg in
  let state := (s', mem) in
  sail_run handle (Sail.translateAddr addr (ST.Load ST.Data) priv)
    (s, mem) (Values.Ok (ST.Physaddr pa, pbmt, meta)) state ttranslate ->
  (len = S more * chunk)%nat ->
  (1 <= chunk)%nat ->
  (len <= 8)%nat ->
  sail_physical_byte_range (vb_ram_base cfg) (vb_ram_size cfg) pa len = true ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) pbmt priv
      (ST.Physaddr pa) (Z.of_nat len) false) state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat len)
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) =
    ST.returnM (Z.of_nat (S more), Z.of_nat chunk) ->
  (forall i, 0 <= i < Z.of_nat (S more) ->
    let current := ST.Physaddr (@SailStdpp.Operators_mwords.add_vec_int 64 pa (i * Z.of_nat chunk)) in
    exists tp tm,
      sail_run handle (Sail.pmpCheck current (Z.of_nat chunk) (ST.Load ST.Data) priv)
        state None state tp /\
      sail_run handle (Sail.within_mmio_readable current (Z.of_nat chunk)) state false state tm) ->
  exists tread,
    sail_run handle (Sail.translate_and_read_value addr (Z.of_nat len) (ST.Load ST.Data) ai
      false false false)
    (s, mem) (Values.Ok (ST.Physaddr pa, scalar_ram_read_payload (sail_main_ram mem) pa len))
    (s', mem) (ttranslate ++ tread).
Proof.
  intros priv addr handle state Htrans Hlen Hpositive Hmax Hrange Hnowrap Hpma Hsplit Hguard.
  destruct (sail_checked_scalar_ram_read cfg s' mem pa len more chunk priv pbmt info tpma
    Hlen Hpositive Hmax Hrange Hnowrap Hpma Hsplit Hguard) as [trace Hread].
  exists trace. unfold Sail.translate_and_read_value.
  eapply sail_run_bind; [exact Htrans |].
  cbn beta iota.
  rewrite <- (app_nil_r trace).
  eapply sail_run_bind with (tr1 := trace) (tr2 := []);
    [apply sail_mem_read_from_checked_scalar; exact Hread | constructor].
Qed.

Lemma scalar_split_from_pma_info (pa : paddr) size :
  let a := ST.Physaddr pa in
  Sail.split_misaligned a size 0
    (if Sail.is_aligned_paddr a size then ST.CannotSplit else ST.CanSplit) =
  Sail.split_misaligned a size 0 ST.CanSplit.
Proof.
  intro a. destruct (Sail.is_aligned_paddr a size) eqn:Halign; [|reflexivity].
  unfold a, Sail.is_aligned_paddr in Halign.
  unfold a, Sail.split_misaligned. now rewrite Halign.
Qed.

Theorem scalar_translated_ram_range_agrees bcfg cfg translate cs priv tlb tlb'
    s s' rom ram (va : vaddr) (pa : paddr) len ai attrs walk translate_trace :
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory rom ram in
  (1 <= len <= 8)%nat ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  translate cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) translate_trace ->
  scalar_data_pma_allows s' false pa (Z.of_nat len) ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  R_pmp cs s' ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len attrs) = None ->
  sail_physical_byte_range (vb_ram_base bcfg) (vb_ram_size bcfg) pa len = true ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s' = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa ->
  exists reads sail_reads,
    scalar_read_ranges translate cfg cs priv [] tlb [(va, len)] (walk ++ reads)
      (LoadOk (mem_read_bytes ram pa len) tlb') /\
    bus_txns_step (ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg)) reads ram ram /\
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.translate_and_read_value (ST.Virtaddr va) (Z.of_nat len) (ST.Load ST.Data) ai
        false false false)
      (s, mem) (Values.Ok (ST.Physaddr pa, scalar_ram_read_payload ram pa len))
      (s', mem) (translate_trace ++ sail_reads).
Proof.
  intros eff mem Hlen Hpriv Hsource Hsail Hsail_pma Hpma Hram Hpmp Hlegal
    Hallowed Hrange Hnowrap Hhtif Hclint Hsig.
  pose proof Hrange as Hbounds. unfold sail_physical_byte_range in Hbounds.
  apply bool_decide_eq_true_1 in Hbounds. destruct Hbounds as [Hlo Hhi].
  destruct (scalar_ram_read_range_success (vb_ram_base bcfg) (vb_ram_size bcfg)
    translate cfg cs priv tlb ram va pa len tlb' attrs walk Hsource Hpma Hram
    Hallowed Hlo Hhi Hnowrap) as (reads & Hread & _ & Hbus).
  destruct Hsail_pma as [tpma Hpmarun].
  set (split := if Sail.is_aligned_paddr (ST.Physaddr pa) (Z.of_nat len)
    then ST.CannotSplit else ST.CanSplit).
  set (info := ST.Build_Phys_Mem_Access_Info split 0).
  assert (Hcheck : sail_run (sail_scalar_physical_effects bcfg)
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) (Z.of_nat len) false) (s', mem) (Values.Ok info) (s', mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (v := Values.Ok info) (s1 := (s', mem)) (tr1 := tpma) (tr2 := []).
    - apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical. exact Hpmarun.
    - constructor. }
  destruct (sail_scalar_ram_pmp_from_source_checks bcfg rom cs s' ram pa len attrs eff
    Hpmp Hlegal Hlen Hram Hallowed) as (more & chunk & Hchunks & Hpositive & Hsplit & Hguards).
  assert (Hsize : Z.of_nat (S more) * Z.of_nat chunk = Z.of_nat len).
  { rewrite <- Nat2Z.inj_mul. now rewrite <- Hchunks. }
  assert (Hsplit' : Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat len)
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) =
    ST.returnM (Z.of_nat (S more), Z.of_nat chunk)).
  { unfold info, split. cbn [ST.Phys_Mem_Access_Info_granule_size_exp ST.Phys_Mem_Access_Info_splittable]. rewrite scalar_split_from_pma_info. exact Hsplit. }
  assert (Hguard' : forall i, 0 <= i < Z.of_nat (S more) ->
    let current := ST.Physaddr (@add_vec_int 64 pa (i * Z.of_nat chunk)) in
    exists tp tm,
      sail_run (sail_scalar_physical_effects bcfg)
        (Sail.pmpCheck current (Z.of_nat chunk) (ST.Load ST.Data) (pmp_sail_priv eff))
        (s', mem) None (s', mem) tp /\
      sail_run (sail_scalar_physical_effects bcfg)
        (Sail.within_mmio_readable current (Z.of_nat chunk)) (s', mem) false (s', mem) tm).
  { intros i Hi current.
    destruct (Hguards i Hi) as [tp Hguard].
    set (a := @add_vec_int 64 pa (i * Z.of_nat chunk)).
    assert (Hoffset : 0 <= i * Z.of_nat chunk < Z.of_nat len).
    { split; [apply Z.mul_nonneg_nonneg; lia |].
      rewrite <- Hsize. apply Z.mul_lt_mono_pos_r; lia. }
    assert (Ha : bv_unsigned a = bv_unsigned pa + i * Z.of_nat chunk).
    { unfold a. rewrite sail_scalar_address_offset, bv_add_Z_unsigned.
      apply bv_wrap_small.
      change (MachineWord.Z_idx 64) with 64%N.
      pose proof (bv_unsigned_in_range 64 pa). lia. }
    change (@bv_unsigned 64%N a = bv_unsigned pa + i * Z.of_nat chunk) in Ha.
    destruct (sail_within_mmio_readable_non_mmio_width (vb_ram_base bcfg) (vb_ram_size bcfg)
      s' ram a (Z.of_nat chunk) ltac:(nia) Hhtif ltac:(rewrite Ha; nia)
      ltac:(rewrite Ha; nia)) as [tm Hmmio].
    exists tp, tm. split; [exact Hguard |].
    eapply ram_read_run_embeds_into_scalar_board with (sr := (s', ram)) (sr' := (s', ram)).
    exact Hmmio. }
  rewrite <- Hpriv in Hsail, Hcheck, Hguard'.
  destruct (sail_translate_and_read_scalar_ram bcfg s s' mem va pa len more chunk ai
    ST.PBMT_PMA tt translate_trace info (tpma ++ []) Hsail Hchunks Hpositive ltac:(lia)
    Hrange Hnowrap Hcheck Hsplit' Hguard') as [sail_reads Hactual].
  exists reads, sail_reads. auto.
Qed.
