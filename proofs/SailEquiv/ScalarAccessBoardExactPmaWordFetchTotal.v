(** * Total word-aligned paired fetch under the exact runtime PMA table *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism HartStateEquiv MachineRegisterEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge FenceEquiv PmpEquiv
  ICacheBoundary BareFetch RamChunks Bitfield JumpAlignment Sv39EquivPmpScan Sv39EquivWalkBody
  ScalarPagingProfilePreservation SatpModePreservation PmpAddressPreservation
  ScalarAccessBoardExactPmaAlignedFetch ScalarAccessBoardExactPmaLowFetchFault
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardFetchReplay ScalarAccessBoardCoherentAlignedFetch
  ScalarAccessBoardSourceFetchTotal ScalarAccessTranslatedAlignment
  ScalarAccessFetchWordProtection ScalarAccessFetchPmpFault ScalarAccessBoardFetchAperture
  ScalarAccessDirectTranslationCache ScalarAccessSourceTranslation
  ScalarAccessOrdinaryTrapHandler ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaResetFrames.

Import ListNotations.
Open Scope Z_scope.

(** The source takes the permitted RAM read on a cache hit as well as a miss.
    The two coherent fetch lemmas also cover actual cache hits independently. *)
Theorem scalar_exact_board_word_aligned_fetch_total h s rom ram :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let pc := hart_pc h in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  sail_misa_c_enabled s ->
  exists txns source result final_tlb fetched trace,
    fetch_instr_direct cfg h txns source /\
    bus_txns_step bus txns ram ram /\
    scalar_board_fetch_agrees final_tlb source result /\
    sail_run handle (Sail.fetch tt) (s, mem) result (fetched, mem) trace /\
    R_hart (set_tlb h final_tlb) fetched /\
    R_scalar_direct_translation_cache final_tlb fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc bus mem handle Hrel Hcache Hpaging Hsatp
    [Htable Hhtif Hukte Hsse Hpbmt] Hlegal Hcoherent Halign HC.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  destruct (scalar_exact_board_translation_total 0x80000000 0 h s rom ram AccFetch pc
    Hsize Hrel Hcache Hpaging Hsatp Hlegal Sv39PermFetch Htable Hhtif Hukte Hsse Hpbmt)
    as (walk & [pa tlb' | exc] & Hsource & Hbus & Htranslation).
  2: { destruct Htranslation as (ttranslate & context & fault & Htranslate & _ &
         Hcause & Hva & _ & Hfault & Hshape).
       destruct (scalar_board_fetch_after_low_translation_fault 0x80000000 h s rom ram walk exc
         context ttranslate fault Hrel (or_introl Halign) Hsource Htranslate Hcause Hva Hfault Hshape)
         as (Hfetch & trace & Hrun & _ & exception & Hexception & Hcontext).
       exists walk, (FetchFault exc pc (hart_tlb h)), (ST.F_Error context), (hart_tlb h), s, trace.
       split; [exact Hfetch|]. split; [exact Hbus|]. split.
       - rewrite Hcontext. now constructor.
       - assert (Hsame : set_tlb h (hart_tlb h) = h) by (destruct h; reflexivity).
         rewrite Hsame. exact (conj Hrun (conj Hrel (conj Hcache (fun _ _ => eq_refl)))). }
  destruct Htranslation as (fetched & ttranslate & Htranslate & _ & Hhart & Hcache' & Hframe).
  assert (Htable' : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) fetched =
    scalar_exact_board_pma_regions 0x80000000) by (now rewrite Hframe by discriminate).
  assert (Hhtif' : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) fetched =
    None) by (now rewrite Hframe by discriminate).
  destruct (pma_check_access cfg pa W2 AccFetch false false) as [attrs |] eqn:Hpma.
  2: { destruct (scalar_exact_board_low_fetch_pma_fault 0x80000000 h s fetched rom ram pa tlb'
         walk ttranslate Hsize Hrel Hhart Hcache' Hframe Hlegal (or_introl Halign)
         HC Hsource Htranslate Htable' Hpma) as (Hfetch & trace & Hrun & _ & _ & _ & _).
       exists walk, (FetchFault ExcInstrAccessFault pc tlb'),
         (ST.F_Error (Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc)),
         tlb', fetched, trace.
       split; [exact Hfetch|]. split; [exact Hbus|]. split; [constructor; constructor|].
       exact (conj Hrun (conj Hhart (conj Hcache' Hframe))). }
  assert (Hpma_allow : pma_check_access cfg pa W2 AccFetch false false <> None) by congruence.
  pose proof (proj1 (scalar_sail_board_fetch_pma_allows_iff_range 0x80000000 0 pa W2 Hsize)
    Hpma_allow) as Hrange.
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  destruct (pmp_check (csr_pmp cs) priv pa W2 AccFetch) eqn:Hpmp.
  2: { assert (Hvirtual : is_aligned pc W4 = true).
       { unfold is_aligned. apply bool_decide_true.
         change (bv_unsigned pc mod 4 = 0).
         rewrite <- Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pc); lia).
         exact Halign. }
       assert (Hphysical : is_aligned pa W4 = true).
       { eapply translate_addr_direct_success_preserves_alignment; eassumption. }
       assert (Hmod : bv_unsigned pa mod 4 = 0).
       { unfold is_aligned in Hphysical. now apply bool_decide_eq_true_1 in Hphysical. }
       assert (Hnowrap : bv_unsigned pa + 4 < bv_modulus 64).
       { unfold range_contains in Hrange. apply bool_decide_eq_true_1 in Hrange as [_ Htop].
         change (bv_unsigned pa + 2 <= 0x100000000) in Htop.
         change (bv_unsigned pa + 4 < 18446744073709551616). lia. }
       assert (Hdeny : pmp_check (csr_pmp cs) priv pa W4 AccFetch = false).
       { rewrite (proj1 (scalar_pmp_word_fetch_matches_halves (csr_pmp cs) priv pa Hmod Hnowrap)).
         exact Hpmp. }
       destruct (scalar_fetch_aligned_pmp_denial board cfg h s fetched rom ram pa tlb' walk
         ttranslate Hrel (R_hart_frame_tlb _ _ _ Hrel Hframe) Hlegal Halign
         (ScalarAccessTranslatedAlignment.scalar_is_aligned_remainder _ _ Hphysical)
         Hnowrap Hsource Htranslate Hdeny) as (Hfetch & trace & Hrun & _).
       exists walk, (FetchFault ExcInstrAccessFault pc tlb'),
         (ST.F_Error (Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc)),
         tlb', fetched, trace.
       split; [exact Hfetch|]. split; [exact Hbus|]. split; [constructor; constructor|].
       exact (conj Hrun (conj Hhart (conj Hcache' Hframe))). }
  destruct (scalar_board_fetch_translated_word_checks 0x80000000 0 cs priv pc pa
    (hart_tlb h) tlb' walk Hsize eq_refl Halign Hsource Hrange Hpmp) as [Hword_range Hword_pmp].
  destruct (is_compressed (ram_half ram pa)) eqn:Hcompressed.
  - destruct (scalar_exact_board_coherent_aligned_rvc_fetch 0x80000000 h s fetched rom ram pa tlb'
      walk false ttranslate Hsize Hrel Hhart Hcache' Hframe Htable' Hhtif' Hlegal Halign
      HC Hcompressed Hsource Hbus Htranslate Hword_range Hword_pmp Hcoherent
      ltac:(discriminate)) as (Hfetch & Hram & _ & trace & Hrun & _ & _ & _).
    do 6 eexists. exact (conj Hfetch (conj Hram (conj
      (ScalarBoardFetchCompressed (ram_half ram pa) _ _) (conj Hrun (conj Hhart (conj Hcache' Hframe)))))).
  - assert (Hbase : bv_extract 0 2 (ram_word32 ram pa) = Z_to_bv 2 3).
    { unfold is_compressed in Hcompressed. apply Bool.negb_false_iff in Hcompressed.
      apply bool_decide_eq_true_1 in Hcompressed.
      unfold ram_word32. rewrite (extract_concat_low 16 16) by lia. now apply bv_eq. }
    destruct (scalar_exact_board_coherent_aligned_fetch32 0x80000000 h s fetched rom ram pa tlb'
      walk false false ttranslate Hsize Hrel Hcache Hhart Hcache' Hframe Htable' Hhtif' Hlegal
      Halign Hbase Hsource Hbus Htranslate Hword_range Hword_pmp Hcoherent
      ltac:(discriminate) ltac:(discriminate)) as (Hfetch & Hram & _ & trace & Hrun & _ & _ & _).
    do 6 eexists. exact (conj Hfetch (conj Hram (conj
      (ScalarBoardFetchBase (ram_word32 ram pa) _ _) (conj Hrun (conj Hhart (conj Hcache' Hframe)))))).
Qed.

Corollary scalar_exact_board_word_aligned_fetch_reflects h s rom ram result final trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let pc := hart_pc h in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  sail_misa_c_enabled s ->
  sail_run handle (Sail.fetch tt) (s, mem) result final trace ->
  exists txns source final_tlb fetched,
    final = (fetched, mem) /\
    fetch_instr_direct cfg h txns source /\
    bus_txns_step bus txns ram ram /\
    scalar_board_fetch_agrees final_tlb source result /\
    R_hart (set_tlb h final_tlb) fetched /\
    R_scalar_direct_translation_cache final_tlb fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc bus mem handle Hrel Hcache Hpaging Hsatp Hcontrols
    Hlegal Hcoherent Halign HC Hrun.
  destruct (scalar_exact_board_word_aligned_fetch_total h s rom ram
    Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Hcoherent Halign HC)
    as (txns & source & agreed & final_tlb & fetched & canonical & Hsource & Hbus &
        Hagrees & Hcanonical & Hhart & Hfetched_cache & Hframe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hcanonical) as (-> & -> & _).
  exists txns, source, final_tlb, fetched. split; [reflexivity|].
  exact (conj Hsource (conj Hbus (conj Hagrees (conj Hhart (conj Hfetched_cache Hframe))))).
Qed.

Corollary scalar_exact_board_reset_has_paired_fetch rom ram :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let mem := mkSailPhysicalMemory rom ram in
  exists txns source result final_tlb fetched trace,
    fetch_instr_direct cfg h txns source /\
    bus_txns_step bus txns ram ram /\
    scalar_board_fetch_agrees final_tlb source result /\
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) result (fetched, mem) trace /\
    R_hart (set_tlb h final_tlb) fetched /\
    R_scalar_direct_translation_cache final_tlb fetched /\
    scalar_exact_board_sv39_controls 0x80000000 fetched.
Proof.
  intros board cfg h s bus mem.
  assert (Hsize : 4 <= 0x80000000 <= 0x80000000) by lia.
  destruct (scalar_exact_board_pma_reset_frames 0x80000000 ram ∅ 0 Hsize)
    as (Hrel & _ & _ & _ & Hcache & _).
  assert (Hcontrols : scalar_exact_board_sv39_controls 0x80000000 s)
    by exact (scalar_exact_board_sv39_controls_at_reset 0x80000000 Hsize).
  assert (HC : sail_misa_c_enabled s).
  { pose proof (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hrel)) as Hmisa.
    change (ST.register_lookup SailPostlude.sail_misa_reg s = csr_misa (hart_csr h)) in Hmisa.
    change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg s) = Z_to_bv 1 1).
    rewrite Hmisa. apply bv_eq. vm_compute. reflexivity. }
  destruct (scalar_exact_board_word_aligned_fetch_total h s rom ram Hrel Hcache
    ltac:(apply reset_hart_scalar_paging_profile) ltac:(apply reset_hart_satp_mode_legal)
    Hcontrols ltac:(apply reset_hart_pmp_addresses_legal)
    ltac:(apply icache_byte_matches_ram_empty) scalar_board_reset_pc_aligned HC)
    as (txns & source & result & final_tlb & fetched & trace &
        Hsource & Hbus & Hagrees & Hrun & Hhart & Hfetched_cache & Hframe).
  exists txns, source, result, final_tlb, fetched, trace.
  exact (conj Hsource (conj Hbus (conj Hagrees (conj Hrun (conj Hhart
    (conj Hfetched_cache (scalar_exact_board_sv39_controls_after_translation
      0x80000000 s fetched Hframe Hcontrols))))))).
Qed.
