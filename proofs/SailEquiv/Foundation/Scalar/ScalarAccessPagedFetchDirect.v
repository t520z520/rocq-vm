(** * Same-page direct-TLB fetch after a successful low-half translation *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge
  HartStateEquiv MachineRegisterEquiv PmpEquiv BareFetch RamChunks
  TrapEquivProjection PrivEquiv_MretSret DirectTlbInvariant
  SailCheckedRamRead SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessPmpScan Sv39EquivPmpScan ScalarAccessPagedFetch
  Sv39EquivWalkRun Sv39EquivWalkBody Sv39EquivTlbHit ScalarAccessPaging ScalarAccessSv39Success.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

Local Lemma scalar_fetch_aligned_unsigned_mod4 (pc : vaddr) :
  Z.rem (bv_unsigned pc) 4 = 0 -> bv_unsigned pc mod 4 = 0.
Proof.
  intro H. rewrite Z.rem_mod_nonneg in H by (pose proof (bv_unsigned_in_range 64 pc); lia).
  exact H.
Qed.

Local Lemma scalar_fetch_aligned_high_address (pc : vaddr) :
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_unsigned (bv_add_Z pc 2) / 4096 = bv_unsigned pc / 4096 /\
  bv_unsigned (bv_add_Z pc 2) mod 4096 = bv_unsigned pc mod 4096 + 2.
Proof.
  intro Halign. pose proof (scalar_fetch_aligned_unsigned_mod4 pc Halign) as Hmod4.
  set (u := bv_unsigned pc) in *.
  pose proof (bv_unsigned_in_range 64 pc) as Hu. fold u in Hu.
  change (0 <= u < 18446744073709551616) in Hu.
  pose proof (Z.div_mod u 4 ltac:(lia)) as Hdiv4.
  assert (Hnowrap : 0 <= u + 2 < 18446744073709551616) by lia.
  assert (Hhigh : bv_unsigned (bv_add_Z pc 2) = u + 2).
  { rewrite bv_add_Z_unsigned. fold u. apply bv_wrap_small. exact Hnowrap. }
  assert (Hoff4 : (u mod 4096) mod 4 = 0).
  { rewrite <- (Znumtheory.Zmod_div_mod 4 4096)
      by (try lia; exists 1024; reflexivity).
    exact Hmod4. }
  pose proof (Z.mod_pos_bound u 4096 ltac:(lia)) as Hoff.
  pose proof (Z.div_mod (u mod 4096) 4 ltac:(lia)) as Hoff_split.
  assert (Hoff2 : 0 <= u mod 4096 + 2 < 4096) by lia.
  pose proof (Z.div_mod u 4096 ltac:(lia)) as Hpage.
  rewrite Hhigh.
  replace (u + 2) with ((u mod 4096 + 2) + (u / 4096) * 4096) by lia.
  split.
  - rewrite Z.div_add, Z.div_small by lia. lia.
  - rewrite Z.mod_add, Z.mod_small by lia. reflexivity.
Qed.

Local Lemma scalar_fetch_aligned_high_extract (pc : vaddr) i n :
  (12 + i + n <= 64)%N ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_extract (12 + i) n (bv_add_Z pc 2) = bv_extract (12 + i) n pc.
Proof.
  intros Hi Halign.
  assert (Hhigh : bv_extract 12 52 (bv_add_Z pc 2) = bv_extract 12 52 pc).
  { apply bv_eq. rewrite !bv_extract_unsigned, !Z.shiftr_div_pow2 by lia.
    change (2 ^ Z.of_N 12) with 4096.
    now rewrite (proj1 (scalar_fetch_aligned_high_address pc Halign)). }
  rewrite <- !(TrapEquivProjection.extract_extract_high_w (W := 64%N) _ i n 12%N 52%N eq_refl Hi).
  now rewrite Hhigh.
Qed.

Lemma scalar_fetch_aligned_high_vpn (pc : vaddr) :
  Z.rem (bv_unsigned pc) 4 = 0 -> va_vpn (bv_add_Z pc 2) = va_vpn pc.
Proof.
  intro Halign. unfold va_vpn.
  exact (scalar_fetch_aligned_high_extract pc 0%N 27%N ltac:(lia) Halign).
Qed.

Lemma scalar_fetch_aligned_high_canonical (pc : vaddr) :
  Z.rem (bv_unsigned pc) 4 = 0 ->
  sv39_va_canonical (bv_add_Z pc 2) = sv39_va_canonical pc.
Proof.
  intro Halign. unfold sv39_va_canonical.
  assert (Hbit : bv_bit (bv_add_Z pc 2) 38 = bv_bit pc 38).
  { rewrite !bv_bit_via_extract.
    pose proof (scalar_fetch_aligned_high_extract pc 26%N 1%N ltac:(lia) Halign) as Hslice.
    change (bv_extract 38 1 (bv_add_Z pc 2) = bv_extract 38 1 pc) in Hslice.
    now rewrite Hslice. }
  pose proof (scalar_fetch_aligned_high_extract pc 27%N 25%N ltac:(lia) Halign) as Hslice.
  change (bv_extract 39 25 (bv_add_Z pc 2) = bv_extract 39 25 pc) in Hslice.
  now rewrite Hbit, Hslice.
Qed.

Lemma scalar_fetch_aligned_high_physical lvl pte (pc : vaddr) :
  Z.rem (bv_unsigned pc) 4 = 0 ->
  pte_compose_paddr lvl pte (bv_add_Z pc 2) =
  bv_add_Z (pte_compose_paddr lvl pte pc) 2.
Proof.
  intro Halign.
  assert (Hoffset : bv_unsigned (bv_extract 0 12 (bv_add_Z pc 2)) =
      bv_unsigned (bv_extract 0 12 pc) + 2).
  { rewrite !bv_extract_0_unsigned.
    change (bv_modulus 12) with 4096.
    change (bv_wrap 12 (bv_unsigned (bv_add_Z pc 2)))
      with (bv_unsigned (bv_add_Z pc 2) mod 4096).
    change (bv_wrap 12 (bv_unsigned pc)) with (bv_unsigned pc mod 4096).
    exact (proj2 (scalar_fetch_aligned_high_address pc Halign)). }
  pose proof (scalar_fetch_aligned_high_extract pc 0%N 9%N ltac:(lia) Halign) as Hlo.
  pose proof (scalar_fetch_aligned_high_extract pc 0%N 18%N ltac:(lia) Halign) as Hmid.
  change (bv_extract 12 9 (bv_add_Z pc 2) = bv_extract 12 9 pc) in Hlo.
  change (bv_extract 12 18 (bv_add_Z pc 2) = bv_extract 12 18 pc) in Hmid.
  destruct lvl; unfold pte_compose_paddr.
  all: rewrite Hoffset, ?Hlo, ?Hmid.
  all: apply bv_eq; rewrite bv_add_Z_unsigned, !Z_to_bv_unsigned;
    unfold bv_wrap, bv_modulus;
    rewrite Z.add_mod_idemp_l by (change (18446744073709551616 <> 0); lia).
  all: f_equal; ring.
Qed.

Local Lemma scalar_pte_compose_shift_mod x off shift n :
  0 <= n <= shift ->
  (Z.shiftl x shift + off) mod (2 ^ n) = off mod (2 ^ n).
Proof.
  intro Hn. rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 2 ^ shift = 2 ^ (shift - n) * 2 ^ n).
  { rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  rewrite Hpow.
  replace (x * (2 ^ (shift - n) * 2 ^ n) + off)
    with (off + (x * 2 ^ (shift - n)) * 2 ^ n) by ring.
  apply Z.mod_add. apply Z.pow_nonzero; lia.
Qed.

Lemma scalar_pte_compose_paddr_low_mod lvl pte (va : vaddr) (bits : N) :
  (bits <= 12)%N ->
  bv_unsigned (pte_compose_paddr lvl pte va) mod (2 ^ Z.of_N bits) =
  bv_unsigned va mod (2 ^ Z.of_N bits).
Proof.
  intro Hbits.
  set (n := Z.of_N bits).
  assert (Hn : 0 <= n <= 12) by (unfold n; lia).
  assert (Hdivide : forall m, n <= m -> (2 ^ n | 2 ^ m)).
  { intros m Hm. exists (2 ^ (m - n)).
    rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  assert (Hoffset : bv_unsigned (bv_extract 0 12 va) mod (2 ^ n) =
      bv_unsigned va mod (2 ^ n)).
  { rewrite bv_extract_0_unsigned. unfold bv_wrap, bv_modulus.
    rewrite <- (Znumtheory.Zmod_div_mod (2 ^ n) (2 ^ Z.of_N 12))
      by (try (apply Z.pow_nonzero; lia); try (apply Z.pow_pos_nonneg; lia); apply Hdivide; lia).
    reflexivity. }
  destruct lvl; unfold pte_compose_paddr;
    rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
    rewrite <- (Znumtheory.Zmod_div_mod (2 ^ n) (2 ^ Z.of_N 64))
      by (try (apply Z.pow_nonzero; lia); try (apply Z.pow_pos_nonneg; lia); apply Hdivide; lia).
  all: try match goal with
    | |- ((?hi + ?lo + ?off) mod _ = _) =>
        replace (hi + lo + off) with (hi + (lo + off)) by ring
    end.
  all: rewrite !scalar_pte_compose_shift_mod by lia; exact Hoffset.
Qed.

Lemma scalar_pte_compose_paddr_alignment lvl pte va width :
  Z.rem (bv_unsigned (pte_compose_paddr lvl pte va)) (width_bytes_Z width) =
  Z.rem (bv_unsigned va) (width_bytes_Z width).
Proof.
  rewrite !Z.rem_mod_nonneg by (try (pose proof (bv_unsigned_in_range 64 va);
    pose proof (bv_unsigned_in_range 64 (pte_compose_paddr lvl pte va)); lia);
    destruct width; cbv [width_bytes_Z width_bytes]; lia).
  destruct width.
  - exact (scalar_pte_compose_paddr_low_mod lvl pte va 0%N ltac:(lia)).
  - exact (scalar_pte_compose_paddr_low_mod lvl pte va 1%N ltac:(lia)).
  - exact (scalar_pte_compose_paddr_low_mod lvl pte va 2%N ltac:(lia)).
  - exact (scalar_pte_compose_paddr_low_mod lvl pte va 3%N ltac:(lia)).
Qed.

Lemma scalar_fetch_compose_aligned lvl pte (pc : vaddr) :
  Z.rem (bv_unsigned pc) 4 = 0 ->
  Z.rem (bv_unsigned (pte_compose_paddr lvl pte pc)) 4 = 0.
Proof.
  intro H. change (Z.rem (bv_unsigned (pte_compose_paddr lvl pte pc)) (width_bytes_Z W4) = 0).
  now rewrite scalar_pte_compose_paddr_alignment.
Qed.

Local Lemma scalar_paged_walk_leaf_perm cfg cs eff acc pc level table txns result err :
  sv39_ptw cfg cs eff acc pc level table txns result err ->
  forall lvl pte, result = Some (lvl, pte) -> pte_check_perm cs eff acc pte = true.
Proof.
  induction 1; intros leaf_lvl leaf_pte Hleaf; try discriminate Hleaf.
  - inversion Hleaf; subst; assumption.
  - now apply IHsv39_ptw with (lvl := leaf_lvl).
Qed.

Local Lemma scalar_direct_lookup_same_vpn tlb asid (a b : vaddr) :
  va_vpn a = va_vpn b ->
  tlb_direct_lookup tlb asid a = tlb_direct_lookup tlb asid b.
Proof.
  intro Hvpn. unfold tlb_direct_lookup, tlb_va_slot. rewrite Hvpn.
  destruct (tlb_direct_slot_entry tlb (tlb_slot_index (va_vpn b))) as [e|]; [|reflexivity].
  unfold tlb_entry_matches_va. now rewrite Hvpn.
Qed.

Local Lemma scalar_direct_lookup_fill_same_va tlb asid va lvl pte global :
  let e := BuildTlbEntry asid (va_vpn va) lvl pte global in
  tlb_slot_unique tlb ->
  tlb_direct_lookup (tlb_direct_fill tlb e) asid va = Some e.
Proof.
  intros e Hunique. unfold tlb_direct_lookup.
  assert (Hslot : tlb_direct_slot_entry (tlb_direct_fill tlb e) (tlb_va_slot va) = Some e).
  { apply tlb_direct_slot_entry_complete.
    - apply tlb_direct_fill_contains_new.
    - reflexivity.
    - now apply tlb_slot_unique_direct_fill. }
  rewrite Hslot.
  assert (Hmatch : tlb_entry_matches_va e asid va = true).
  { unfold tlb_entry_matches_va, e. cbn.
    rewrite bool_decide_true by reflexivity. rewrite orb_true_r. cbn [andb].
    destruct lvl; now rewrite bool_decide_true by reflexivity. }
  now rewrite Hmatch.
Qed.

(** The high half is a direct hit on the state produced by the low half.
    For a walked low half the entry is the fill itself, not a choice from
    the relaxed TLB set relation. *)
Theorem scalar_direct_fetch32_high_half cfg cs tlb priv pc txns pa tlb' :
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active cs priv = true ->
  tlb_slot_unique tlb ->
  translate_addr_direct cfg cs tlb priv AccFetch pc txns (TransOk pa tlb') ->
  Z.rem (bv_unsigned pa) 4 = 0 /\
  translate_addr_direct cfg cs tlb' priv AccFetch (bv_add_Z pc 2) []
    (TransOk (bv_add_Z pa 2) tlb').
Proof.
  intros Halign Hactive Hunique Hlow.
  pose proof (scalar_fetch_aligned_high_vpn pc Halign) as Hvpn.
  pose proof (scalar_fetch_aligned_high_canonical pc Halign) as Hcanonical.
  remember (TransOk pa tlb') as result eqn:Hresult.
  destruct Hlow as
    [eff Hbare | eff Hany Hnoncanonical | e eff Hany Hcanon Hlookup Hperm |
     e eff Hany Hcanon Hlookup Hperm | walk lvl pte eff Hany Hcanon Hmiss Hwalk entry |
     walk exc eff Hany Hcanon Hmiss Hwalk]; try discriminate Hresult.
  - change (translation_active cs priv = false) in Hbare.
    now rewrite Hactive in Hbare.
  - inversion Hresult; subst. split.
    + now apply scalar_fetch_compose_aligned.
    + rewrite <- scalar_fetch_aligned_high_physical by exact Halign.
      eapply TransDirect_TlbHitOk with (e := e).
      * exact Hactive.
      * now rewrite Hcanonical.
      * now rewrite (scalar_direct_lookup_same_vpn _ _ _ _ Hvpn).
      * exact Hperm.
  - inversion Hresult; subst. split.
    + now apply scalar_fetch_compose_aligned.
    + set (e := BuildTlbEntry (satp_asid (csr_satp cs)) (va_vpn pc) lvl pte
        (ptw_trace_global walk)).
      change (translate_addr_direct cfg cs (tlb_direct_fill tlb e) priv AccFetch
        (bv_add_Z pc 2) [] (TransOk
          (bv_add_Z (pte_compose_paddr lvl pte pc) 2) (tlb_direct_fill tlb e))).
      rewrite <- scalar_fetch_aligned_high_physical by exact Halign.
      eapply TransDirect_TlbHitOk with (e := e).
      * exact Hactive.
      * now rewrite Hcanonical.
      * rewrite (scalar_direct_lookup_same_vpn _ _ _ _ Hvpn).
        unfold e. now apply scalar_direct_lookup_fill_same_va.
      * unfold e. cbn. eapply scalar_paged_walk_leaf_perm; [exact Hwalk | reflexivity].
Qed.

Lemma scalar_fetch_word_range_halves base size pa :
  paddr_valid pa = true ->
  range_contains base size pa W4 = true ->
  range_contains base size pa W2 = true /\
  range_contains base size (bv_add_Z pa 2) W2 = true.
Proof.
  intros Hpa Hwhole. unfold paddr_valid in Hpa. apply bool_decide_eq_true_1 in Hpa.
  unfold range_contains in *. apply bool_decide_eq_true_1 in Hwhole.
  assert (Hhi : bv_unsigned (bv_add_Z pa 2) = bv_unsigned pa + 2).
  { rewrite bv_add_Z_unsigned. apply bv_wrap_small.
    pose proof (bv_unsigned_in_range 64 pa) as Hbounds.
    change (bv_unsigned pa < 72057594037927936) in Hpa.
    change (0 <= bv_unsigned pa + 2 < 18446744073709551616). lia. }
  split; apply bool_decide_true; rewrite ?Hhi;
    cbv [width_bytes_Z width_bytes] in *; lia.
Qed.

(** The physical instruction read can be built from source PMP permission,
    related PMP entries and the selected executable Sail PMA. *)
Theorem sail_scalar_ifetch4_from_permissions bcfg cs s rom ram pa priv region :
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let sp := pmp_sail_priv priv in
  Z.rem (bv_unsigned pa) 4 = 0 ->
  range_contains base size pa W4 = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) 4 = Some region ->
  ST.PMA_executable (ST.PMA_Region_attributes region) = true ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa + 4 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa + 4 ->
  exists tr, sail_run handle
    (Sail.mem_read (ST.InstructionFetch tt) ST.PBMT_PMA sp (ST.Physaddr pa) 4 false false false)
    (s, mem) (Values.Ok (ram_word32 ram pa)) (s, mem) tr.
Proof.
  intros base size mem handle sp Halign Hrange Hrelated Hlegal Hperm Hregion Hexec Hhtif Hclint Hsig.
  destruct (sail_check_pma_ifetch_aligned4 base size s ram sp pa region Halign Hregion Hexec)
    as [tpma Hpma].
  destruct (sail_within_mmio_readable_non_mmio base size s ram pa Hhtif Hclint Hsig)
    as [tmmio Hmmio].
  pose proof (ram_read_run_embeds_into_scalar_board bcfg rom _ _ _ _ _ _ Hpma) as Hpma_board.
  pose proof (ram_read_run_embeds_into_scalar_board bcfg rom _ _ _ _ _ _ Hmmio) as Hmmio_board.
  destruct (sail_scalar_pmp_scan_from_table_on_board bcfg rom cs s ram pa 4 priv AccFetch
    Hrelated Hlegal ltac:(change (0 <= 4 < 18446744073709551616); lia)) as [tpmp Hpmp].
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 4 (ST.InstructionFetch tt) sp)
    (s, mem) (scalar_pmp_result AccFetch (pmp_check (csr_pmp cs) priv pa W4 AccFetch))
    (s, mem) tpmp) in Hpmp.
  rewrite Hperm in Hpmp.
  eapply sail_scalar_mem_read4_ifetch_from_checks with (info :=
    {| ST.Phys_Mem_Access_Info_splittable := ST.CannotSplit;
       ST.Phys_Mem_Access_Info_granule_size_exp := 0 |})
    (t_pma := tpma) (t_pmp := tpmp) (t_mmio := tmmio).
  - exact Hrange.
  - exact Hpma_board.
  - apply sail_split_misaligned_aligned4. exact Halign.
  - exact Hpmp.
  - exact Hmmio_board.
Qed.

Theorem scalar_paged_fetch32_direct_from_low bcfg cfg h s s' rom ram pa tlb' pte region t_translate :
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let pa_hi := bv_add_Z pa 2 in
  let word := ram_word32 ram pa in
  let ic1 := icache_insert_half (hart_icache h) pa (ram_half ram pa) in
  let ic2 := icache_insert_half ic1 pa_hi (ram_half ram pa_hi) in
  let txns := (pte ++ [ram_read_txn ram RFetch (pa, W2)]) ++ [ram_read_txn ram RFetch (pa_hi, W2)] in
  R_hart h s ->
  R_pmp cs s' ->
  translation_active cs priv = true ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_extract 0 2 word = Z_to_bv 2 3 ->
  tlb_slot_unique (hart_tlb h) ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc pte (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) pte ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) t_translate ->
  paddr_valid pa = true ->
  range_contains base size pa W4 = true ->
  fetch_permission cfg cs priv pa ->
  fetch_permission cfg cs priv pa_hi ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s')
    (ST.Physaddr pa) 4 = Some region ->
  ST.PMA_executable (ST.PMA_Region_attributes region) = true ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s' = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa + 4 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa + 4 ->
  fetch_instr_direct cfg h txns (FetchOk 4 word (decode32 word) tlb' ic2) /\
  bus_txns_step (ram_bus_step base size) txns ram ram /\
  exists bytes_trace fetch_trace,
    sail_run handle (Sail.fetch_bytes pc pc 4) (s, mem)
      (ST.FetchBytes_Success (width := 4) word) (s', mem) bytes_trace /\
    sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Base word) (s', mem) fetch_trace.
Proof.
  intros pc cs priv base size mem handle pa_hi word ic1 ic2 txns Hrel Hpmp Hactive Hpc Halignword
    Hunique Hlow Hptw Htranslate Hpa Hrange Hperm1 Hperm2 Hlegal Hallow Hregion Hexec Hhtif Hclint Hsig.
  destruct (scalar_direct_fetch32_high_half cfg cs (hart_tlb h) priv pc pte pa tlb'
    Hpc Hactive Hunique Hlow) as [Hpa_align Hhigh].
  destruct (scalar_fetch_word_range_halves base size pa Hpa Hrange) as [Hrange1 Hrange2].
  destruct (sail_scalar_ifetch4_from_permissions bcfg cs s' rom ram pa priv region
    Hpa_align Hrange Hpmp Hlegal Hallow Hregion Hexec Hhtif Hclint Hsig) as [tr Hread].
  pose proof (R_hart_pc h s Hrel) as Hpc_related.
  pose proof (R_hart_privilege h s Hrel) as Hpriv_related.
  exact (scalar_paged_fetch32_agrees translate_addr_direct bcfg cfg h s s' rom ram pa tlb' tlb'
    pte [] ST.PBMT_PMA t_translate tr (eq_sym Hpc_related) Hpriv_related Hpc Halignword
    Hlow Hhigh Hperm1 Hperm2 Hrange1 Hrange2 Hptw ltac:(constructor) Htranslate Hread).
Qed.

(** In the cached case the existing checked Sail theorem uses the same
    entry as the direct source lookup. The architectural paging profile
    supplies both extension and XLEN observations. *)
Theorem scalar_paged_fetch_cached_low_agrees bcfg cfg h s rom ram e sent :
  let pc := hart_pc h in
  let cs := hart_csr h in
  let tlb := hart_tlb h in
  let priv := hart_priv h in
  let sp := pmp_sail_priv priv in
  let asid := satp_asid (csr_satp cs) in
  let pa := pte_compose_paddr (tlb_level e) (tlb_pte e) pc in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h s ->
  scalar_paging_registers cs priv s ->
  translation_active cs priv = true ->
  sv39_va_canonical pc = true ->
  tlb_direct_lookup tlb asid pc = Some e ->
  R_sv39_tlb_hit_entry e sent ->
  vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
    (Sail.tlb_hash 39 (va_vpn pc) ST.S_Stage) = Some sent ->
  (sp = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  pte_is_valid_shape (tlb_pte e) = true ->
  pte_is_leaf (tlb_pte e) = true ->
  pte_check_perm cs priv AccFetch (tlb_pte e) = true ->
  translate_addr_direct cfg cs tlb priv AccFetch pc [] (TransOk pa tlb) /\
  exists trace,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt) sp)
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s, mem) trace /\
    ptw_read_txns base size trace = [].
Proof.
  intros pc cs tlb priv sp asid pa base size mem Hrel Hpaging Hactive Hcanon Hlookup
    Hentry Hslot Hukte Hsse Hpbmt Hshape Hleaf Hperm.
  assert (Hnonmachine : priv <> PrivM).
  { intro Hmachine. unfold translation_active in Hactive. rewrite Hmachine in Hactive.
    discriminate Hactive. }
  destruct (Hpaging Hnonmachine) as (_ & Hmisa & Hsxl & _).
  assert (Hp : sv39_permission_priv priv sp).
  { unfold sp. destruct priv; [constructor | constructor | contradiction]. }
  assert (He : e ∈ tlb /\ tlb_entry_matches_va e asid pc = true).
  { unfold tlb_direct_lookup in Hlookup.
    destruct (tlb_direct_slot_entry tlb (tlb_va_slot pc)) as [entry|] eqn:Hslot_source;
      try discriminate Hlookup.
    destruct (tlb_entry_matches_va entry asid pc) eqn:Hmatch; try discriminate Hlookup.
    injection Hlookup as <-. split; [|exact Hmatch].
    exact (proj1 (tlb_direct_slot_entry_sound _ _ _ Hslot_source)). }
  destruct He as [Hin Hmatch].
  split.
  - eapply TransDirect_TlbHitOk with (e := e);
      [exact Hactive | exact Hcanon | exact Hlookup | exact Hperm].
  - exact (proj2 (scalar_sv39_cached_success_agrees bcfg cfg h s rom ram AccFetch pc
      (ST.InstructionFetch tt) sp e sent Hrel Hactive Hcanon Hp Sv39PermFetch Hmisa Hsxl
      Hukte Hsse Hpbmt Hin Hentry Hslot Hmatch Hshape Hleaf Hperm)).
Qed.
