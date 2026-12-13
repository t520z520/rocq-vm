(** * Word-aligned instruction fetch denied by the generated PMP scan *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed SailCheckedRamRead
  PCBridge ClockBridge HartStateEquiv PmpEquiv BoundaryOutcomeAgreement MemMisalignedMacro
  ScalarAccessBoardLowFetchFault ScalarAccessFetchWordProtection
  ScalarAccessFetchProtectionFault ScalarAccessPmpScan Sv39EquivPmpScan.

Open Scope Z_scope.

Local Ltac fetch_reject_extra :=
  intros T e st; destruct st as [registers memory]; reflexivity.

Local Lemma scalar_fetch_address_zero (pa : paddr) : @add_vec_int 64 pa 0 = pa.
Proof.
  change (bv_add pa (Z_to_bv 64 0) = pa).
  apply bv_eq. rewrite bv_add_unsigned.
  change (bv_wrap 64 (bv_unsigned pa + 0) = bv_unsigned pa).
  rewrite Z.add_0_r. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Lemma sail_checked_ifetch4_pmp_denied board mem s (pa : paddr) priv info t_pma t_pmp :
  let handle := sail_scalar_physical_effects board in
  sail_run handle (Sail.check_pma_with_pmp_priority (ST.InstructionFetch tt)
    ST.PBMT_PMA priv (ST.Physaddr pa) 4 false) (s, mem) (Values.Ok info) (s, mem) t_pma ->
  Sail.split_misaligned (ST.Physaddr pa) 4
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 4) ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 4 (ST.InstructionFetch tt) priv)
    (s, mem) (Some (ST.E_Fetch_Access_Fault tt)) (s, mem) t_pmp ->
  exists tr, sail_run handle (Sail.checked_mem_read (ST.InstructionFetch tt)
    ST.PBMT_PMA priv (ST.Physaddr pa) 4 false false false false)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Fetch_Access_Fault tt)) (s, mem) tr.
Proof.
  intros handle Hpma Hsplit Hpmp.
  eexists. unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [fetch_reject_extra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.bits_of_physaddr
    Sail.read_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta. unfold ST.Defs.untilMT.
  rewrite MemMisalignedMacro.untilMT'_unfold.
  destruct (Z_ge_dec 1 0) as [g|g]; [|lia].
  cbn beta iota zeta.
  rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
  change (0 * 4) with 0. rewrite scalar_fetch_address_zero.
  eapply run_lift_then_catch3; [fetch_reject_extra | exact Hpmp |].
  cbn beta iota zeta. unfold ST.Defs.bind0.
  cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind].
  constructor.
Qed.

(** At a word-aligned physical address a four-byte PMP denial is also the
    low two-byte denial in the source. When execute PMA allows the access,
    Sail rejects in its first read-loop iteration before any data access. *)
Theorem scalar_fetch_aligned_pmp_fault board cfg h s fetched rom ram pa tlb' txns t_translate region :
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  R_hart h s ->
  R_hart h fetched ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  Z.rem (bv_unsigned pa) 4 = 0 ->
  bv_unsigned pa + 4 < bv_modulus 64 ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc txns (TransOk pa tlb') ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (fetched, mem) t_translate ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = false ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) fetched)
    (ST.Physaddr pa) 4 = Some region ->
  ST.PMA_executable (ST.PMA_Region_attributes region) = true ->
  fetch_instr_direct cfg h txns (FetchFault ExcInstrAccessFault pc tlb') /\
  let ctx := Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc in
  exists trace, sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Error ctx) (fetched, mem) trace /\
    sail_exception_outcome ctx = HTrap false (exception_code ExcInstrAccessFault) pc.
Proof.
  intros pc cs priv mem handle Hrel Hfetched Hlegal Hpc_align Hpa_align Hbounds
    Hsource Htranslate Hdenied Hregion Hexec.
  assert (Hbit : bv_bit pc 0 = false).
  { unfold bv_bit. change (Z.testbit (bv_unsigned pc) 0 = false).
    rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 2 0) by lia.
    change (2 ^ 2) with 4.
    rewrite <- Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pc); lia).
    rewrite Hpc_align. reflexivity. }
  split.
  { apply Fetch_LoFault; [exact Hbit |].
    apply FetchHalf_PmpPmaFault with (pa := pa); [exact Hsource|left].
    assert (Hmod : bv_unsigned pa mod 4 = 0).
    { rewrite <- Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pa); lia).
      exact Hpa_align. }
    destruct (scalar_pmp_word_fetch_matches_halves (csr_pmp cs) priv pa Hmod Hbounds)
      as [Hlo _].
    change (pmp_check (csr_pmp cs) priv pa W2 AccFetch = false). now rewrite <- Hlo. }
  set (sp := pmp_sail_priv priv).
  destruct (sail_check_pma_ifetch_aligned4 (vb_ram_base board) (vb_ram_size board)
    fetched ram sp pa region Hpa_align Hregion Hexec) as [t_pma Hpma].
  pose proof (ram_read_run_embeds_into_scalar_board board rom _ _ _ _ _ _ Hpma) as Hpma_board.
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs fetched ram pa 4 priv AccFetch
    (R_hart_pmp _ _ Hfetched) Hlegal ltac:(change (0 <= 4 < 18446744073709551616); lia))
    as [t_pmp Hpmp].
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 4
    (ST.InstructionFetch tt) sp) (fetched, mem)
    (scalar_pmp_result AccFetch (pmp_check (csr_pmp cs) priv pa W4 AccFetch))
    (fetched, mem) t_pmp) in Hpmp.
  rewrite Hdenied in Hpmp.
  destruct (sail_checked_ifetch4_pmp_denied board mem fetched pa sp _ t_pma t_pmp
    Hpma_board (sail_split_misaligned_aligned4 pa 0 ST.CannotSplit Hpa_align) Hpmp)
    as [t_checked Hchecked].
  destruct (sail_mem_read_ifetch_denied_from_checked board fetched mem (ST.Physaddr pa) 4
    ST.PBMT_PMA sp _ _ Hchecked) as [t_read Hread].
  assert (Hpriv : ST.register_lookup sail_priv_reg s = pmp_sail_priv priv).
  { rewrite (R_hart_privilege _ _ Hrel). unfold priv. now destruct (hart_priv h). }
  assert (Hpriv' : ST.register_lookup sail_priv_reg fetched = pmp_sail_priv priv).
  { rewrite (R_hart_privilege _ _ Hfetched). unfold priv. now destruct (hart_priv h). }
  assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
  destruct (sail_fetch_bytes_early_access_fault board mem s fetched priv pc pc pa 4
    ST.PBMT_PMA t_translate t_read Hpriv Hpriv' Htranslate Hread) as [t_bytes Hbytes].
  destruct (sail_scalar_fetch_aligned_error_from_bytes board mem s fetched
    (Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc) t_bytes
    ltac:(rewrite Hpc; assumption) ltac:(rewrite Hpc; exact Hbytes)) as [trace Hfetch].
  exists trace.
  split; [exact Hfetch | reflexivity].
Qed.

(** PMP denial alone suffices at the two aligned widths. The generated PMA
    result determines whether Sail consults PMP in the priority check or in
    the first read-loop iteration. *)
Corollary scalar_fetch_aligned_pmp_denial board cfg h s fetched rom ram pa tlb' txns t_translate :
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  R_hart h s ->
  R_hart h fetched ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  Z.rem (bv_unsigned pa) 4 = 0 ->
  bv_unsigned pa + 4 < bv_modulus 64 ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc txns (TransOk pa tlb') ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (fetched, mem) t_translate ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = false ->
  fetch_instr_direct cfg h txns (FetchFault ExcInstrAccessFault pc tlb') /\
  let ctx := Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc in
  exists trace, sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Error ctx) (fetched, mem) trace /\
    sail_exception_outcome ctx = HTrap false (exception_code ExcInstrAccessFault) pc.
Proof.
  intros pc cs priv mem handle Hrel Hfetched Hlegal Hpc_align Hpa_align Hbounds
    Hsource Htranslate Hdenied.
  assert (Hmod : bv_unsigned pa mod 4 = 0).
  { rewrite <- Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pa); lia).
    exact Hpa_align. }
  destruct (scalar_pmp_word_fetch_matches_halves (csr_pmp cs) priv pa Hmod Hbounds)
    as [Hlo _].
  assert (Hhalf : pmp_check (csr_pmp cs) priv pa W2 AccFetch = false) by now rewrite <- Hlo.
  destruct (Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) fetched)
      (ST.Physaddr pa) 4) as [region|] eqn:Hregion.
  - destruct (ST.PMA_executable (ST.PMA_Region_attributes region)) eqn:Hexec.
    + exact (scalar_fetch_aligned_pmp_fault board cfg h s fetched rom ram pa tlb' txns t_translate
        region Hrel Hfetched Hlegal Hpc_align Hpa_align Hbounds Hsource Htranslate Hdenied Hregion Hexec).
    + apply (scalar_fetch_aligned_early_pma_fault board cfg h s fetched rom ram pa tlb' txns t_translate
        Hrel Hfetched Hlegal Hpc_align Hsource Htranslate (or_introl Hhalf)).
      unfold sail_fetch_pma_denied. now rewrite Hregion.
  - apply (scalar_fetch_aligned_early_pma_fault board cfg h s fetched rom ram pa tlb' txns t_translate
      Hrel Hfetched Hlegal Hpc_align Hsource Htranslate (or_introl Hhalf)).
    unfold sail_fetch_pma_denied. now rewrite Hregion.
Qed.
