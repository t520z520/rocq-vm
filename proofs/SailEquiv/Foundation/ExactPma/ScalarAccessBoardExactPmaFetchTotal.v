(** * Same source and generated fetch for both even PC residues *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv FenceEquiv JumpAlignment
  ICacheBoundary BareFetch ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan Sv39EquivWalkBody
  ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaHalfFetch ScalarAccessBoardExactPmaSplitFetch
  ScalarAccessBoardExactPmaLowFetchFault ScalarAccessBoardExactPmaHalfwordPmpFault
  ScalarAccessBoardExactPmaHighTranslationFault ScalarAccessBoardExactPmaHighProtectionFault
  ScalarAccessBoardExactPmaWordFetchTotal ScalarAccessBoardFetchReplay
  ScalarAccessBoardCoherentRvcAnyEven ScalarAccessBoardSourceFetchTotal
  ScalarAccessDirectTranslationCache ScalarAccessOrdinaryTrapHandler.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_exact_board_fetch_match h s rom ram txns source result final_tlb fetched trace : Prop :=
  let mem := mkSailPhysicalMemory rom ram in
  fetch_instr_direct cfg h txns source /\
  bus_txns_step bus txns ram ram /\
  scalar_board_fetch_agrees final_tlb source result /\
  sail_run handle (Sail.fetch tt) (s, mem) result (fetched, mem) trace /\
  R_hart (set_tlb h final_tlb) fetched /\
  R_scalar_direct_translation_cache final_tlb fetched /\
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).

Local Lemma scalar_exact_board_fetch_half_checks cs priv pa :
  (range_contains (vb_ram_base board) (vb_ram_size board) pa W2 = true /\
    pmp_check (csr_pmp cs) priv pa W2 AccFetch = true) \/
  (pmp_check (csr_pmp cs) priv pa W2 AccFetch = false \/
    pma_check_access cfg pa W2 AccFetch false false = None).
Proof.
  destruct (pmp_check (csr_pmp cs) priv pa W2 AccFetch) eqn:Hpmp; [|now right; left].
  destruct (pma_check_access cfg pa W2 AccFetch false false) eqn:Hpma; [|now right; right].
  left. split; [|reflexivity].
  apply (proj1 (scalar_sail_board_fetch_pma_allows_iff_range 0x80000000 0 pa W2 ltac:(lia))).
  change (pma_check_access cfg pa W2 AccFetch false false <> None).
  congruence.
Qed.

Local Lemma scalar_exact_board_pack_access_fault h s rom ram fetched trace txns addr tlb' :
  fetch_instr_direct cfg h txns (FetchFault ExcInstrAccessFault addr tlb') ->
  bus_txns_step bus txns ram ram ->
  sail_run handle (Sail.fetch tt) (s, mkSailPhysicalMemory rom ram)
    (ST.F_Error (Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) addr))
    (fetched, mkSailPhysicalMemory rom ram) trace ->
  R_hart (set_tlb h tlb') fetched ->
  R_scalar_direct_translation_cache tlb' fetched ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s) ->
  exists txns source result final_tlb fetched trace,
    scalar_exact_board_fetch_match h s rom ram txns source result final_tlb fetched trace.
Proof.
  intros Hsource Hbus Hrun Hhart Hcache Hframe.
  exists txns, (FetchFault ExcInstrAccessFault addr tlb'),
    (ST.F_Error (Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) addr)),
    tlb', fetched, trace.
  unfold scalar_exact_board_fetch_match.
  split; [exact Hsource|]. split; [exact Hbus|]. split; [constructor; constructor|].
  exact (conj Hrun (conj Hhart (conj Hcache Hframe))).
Qed.

Theorem scalar_exact_board_halfword_residue_fetch_total h s rom ram :
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  Z.rem (bv_unsigned (hart_pc h)) 4 = 2 ->
  sail_misa_c_enabled s ->
  exists txns source result final_tlb fetched trace,
    scalar_exact_board_fetch_match h s rom ram txns source result final_tlb fetched trace.
Proof.
  intros Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Hcoherent Hrem HC.
  pose proof Hcontrols as [Htable Hhtif Hukte Hsse Hpbmt].
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  set (pc := hart_pc h).
  set (hi := bv_add_Z pc 2).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  destruct (scalar_exact_board_translation_total 0x80000000 0 h s rom ram AccFetch pc
    Hsize Hrel Hcache Hpaging Hsatp Hlegal Sv39PermFetch Htable Hhtif Hukte Hsse Hpbmt)
    as (low & [pa1 tlb1 | exc] & Hlow & Hbus1 & Hstage1).
  2: { destruct Hstage1 as (ttranslate & context & fault & Htranslate & _ &
         Hcause & Hva & _ & Hfault & Hshape).
       destruct (scalar_board_fetch_after_low_translation_fault 0x80000000 h s rom ram low exc
         context ttranslate fault Hrel (or_intror (conj Hrem HC)) Hlow Htranslate
         Hcause Hva Hfault Hshape)
         as (Hfetch & trace & Hrun & _ & exception & Hexception & Hcontext).
       exists low, (FetchFault exc pc (hart_tlb h)), (ST.F_Error context), (hart_tlb h), s, trace.
       unfold scalar_exact_board_fetch_match.
       split; [exact Hfetch|]. split; [exact Hbus1|]. split.
       - rewrite Hcontext. now constructor.
       - assert (Hsame : set_tlb h (hart_tlb h) = h) by (destruct h; reflexivity).
         rewrite Hsame. exact (conj Hrun (conj Hrel (conj Hcache (fun _ _ => eq_refl)))). }
  destruct Hstage1 as (first & t1 & Htranslate1 & _ & Hhart1 & Hcache1 & Hframe1).
  pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 s first Hframe1 Hcontrols)
    as Hcontrols1.
  destruct (scalar_exact_board_fetch_half_checks cs priv pa1) as [[Hrange1 Hpmp1] | [Hpmp1 | Hpma1]].
  2: { destruct (scalar_board_low_fetch_halfword_pmp_fault 0x80000000 h s first rom ram
         pa1 tlb1 low t1 Hrel Hhart1 Hcache1 Hframe1 Hlegal Hrem HC Hlow Htranslate1 Hpmp1)
         as (Hfetch & trace & Hrun & _ & _ & _ & _).
       exact (scalar_exact_board_pack_access_fault h s rom ram first trace low pc tlb1
         Hfetch Hbus1 Hrun Hhart1 Hcache1 Hframe1). }
  2: { destruct (scalar_exact_board_low_fetch_pma_fault 0x80000000 h s first rom ram
         pa1 tlb1 low t1 Hsize Hrel Hhart1 Hcache1 Hframe1 Hlegal (or_intror Hrem) HC
         Hlow Htranslate1 (scalar_exact_board_sv39_pma _ _ Hcontrols1) Hpma1)
         as (Hfetch & trace & Hrun & _ & _ & _ & _).
       exact (scalar_exact_board_pack_access_fault h s rom ram first trace low pc tlb1
         Hfetch Hbus1 Hrun Hhart1 Hcache1 Hframe1). }
  destruct (is_compressed (ram_half ram pa1)) eqn:Hcompressed.
  - destruct (scalar_exact_board_coherent_halfword_rvc_fetch 0x80000000 h s first rom ram
      pa1 tlb1 low false t1 Hsize Hrel Hhart1 Hcache1 Hframe1
      (scalar_exact_board_sv39_pma _ _ Hcontrols1) (scalar_exact_board_sv39_htif _ _ Hcontrols1)
      Hlegal Hrem HC Hcompressed Hlow Hbus1 Htranslate1 Hrange1 Hpmp1 Hcoherent
      ltac:(discriminate)) as (Hfetch & Hram & _ & trace & Hrun & _ & _ & _).
    unfold scalar_exact_board_fetch_match.
    do 6 eexists. exact (conj Hfetch (conj Hram (conj
      (ScalarBoardFetchCompressed (ram_half ram pa1) _ _) (conj Hrun (conj Hhart1 (conj Hcache1 Hframe1)))))).
  - pose proof Hcontrols1 as [Htable1 Hhtif1 Hukte1 Hsse1 Hpbmt1].
    destruct (scalar_exact_board_translation_total 0x80000000 0 (set_tlb h tlb1) first rom ram AccFetch hi
      Hsize Hhart1 Hcache1 Hpaging Hsatp Hlegal Sv39PermFetch Htable1 Hhtif1 Hukte1 Hsse1 Hpbmt1)
      as (high & [pa2 tlb2 | exc] & Hhigh & Hbus2 & Hstage2).
    2: { destruct (scalar_exact_board_high_fetch_translation_fault 0x80000000 h s first rom ram
           pa1 tlb1 low high false exc t1 Hsize Hrel Hhart1 Hcache1 Hframe1 Hpaging Hsatp
           Hcontrols Hlegal Hrem HC Hcompressed Hlow Hhigh Hbus1 Hbus2 Htranslate1 Hrange1 Hpmp1
           Hcoherent ltac:(discriminate)) as
             (Hfetch & Hram & trace & context & _ & Hrun & _ & _ & _ & _ & _ & _ & exception & Hexception & Hcontext).
         unfold scalar_exact_board_fetch_match.
         eexists. exists (FetchFault exc hi tlb1), (ST.F_Error context), tlb1, first, trace.
         split; [exact Hfetch|]. split; [exact Hram|]. split.
         - rewrite Hcontext. now constructor.
         - exact (conj Hrun (conj Hhart1 (conj Hcache1 Hframe1))). }
    destruct Hstage2 as (second & t2 & Htranslate2 & _ & Hhart2 & Hcache2 & Hframe2).
    destruct (scalar_exact_board_fetch_half_checks cs priv pa2) as [[Hrange2 Hpmp2] | Hdenial].
    + destruct (scalar_exact_board_coherent_split_fetch 0x80000000 h s first second rom ram
        pa1 pa2 tlb1 tlb2 low high false false t1 t2 Hsize Hrel Hhart1 Hhart2 Hcache1 Hcache2
        Hframe1 Hframe2 Hcontrols Hlegal Hrem HC Hcompressed Hlow Hhigh Hbus1 Hbus2
        Htranslate1 Htranslate2 Hrange1 Hrange2 Hpmp1 Hpmp2 Hcoherent ltac:(discriminate)
        ltac:(discriminate)) as (Hfetch & Hram & _ & trace & Hrun & Hhart & Hcache' & Hframe).
      unfold scalar_exact_board_fetch_match.
      do 6 eexists. exact (conj Hfetch (conj Hram (conj
        (ScalarBoardFetchBase (bv_concat 32 (ram_half ram pa2) (ram_half ram pa1)) _ _)
        (conj Hrun (conj Hhart (conj Hcache' Hframe)))))).
    + destruct (scalar_exact_board_high_fetch_protection_fault 0x80000000 h s first second rom ram
        pa1 pa2 tlb1 tlb2 low high t1 t2 false Hsize Hrel Hhart1 Hhart2 Hcache1 Hcache2
        Hframe1 Hframe2 Hcontrols Hlegal Hrem HC Hcompressed Hlow Hhigh Hbus1 Hbus2
        Htranslate1 Htranslate2 Hrange1 Hpmp1 Hcoherent ltac:(discriminate) Hdenial)
        as (Hfetch & Hram & final & trace & Hrun & _ & Hhart & Hcache' & Hframe).
      exact (scalar_exact_board_pack_access_fault h s rom ram final trace _ hi tlb2
        Hfetch Hram Hrun Hhart Hcache' Hframe).
Qed.

Theorem scalar_exact_board_even_fetch_total h s rom ram :
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  is_aligned (hart_pc h) W2 = true ->
  sail_misa_c_enabled s ->
  exists txns source result final_tlb fetched trace,
    scalar_exact_board_fetch_match h s rom ram txns source result final_tlb fetched trace.
Proof.
  intros Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Hcoherent Halign HC.
  destruct (ScalarAccessBoardCoherentRvcAnyEven.scalar_pc_half_aligned_rem4_cases _ Halign)
    as [Hword | Hhalf].
  - exact (scalar_exact_board_word_aligned_fetch_total h s rom ram Hrel Hcache Hpaging Hsatp
      Hcontrols Hlegal Hcoherent Hword HC).
  - exact (scalar_exact_board_halfword_residue_fetch_total h s rom ram Hrel Hcache Hpaging
      Hsatp Hcontrols Hlegal Hcoherent Hhalf HC).
Qed.

Corollary scalar_exact_board_even_fetch_reflects h s rom ram result final trace :
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  is_aligned (hart_pc h) W2 = true ->
  sail_misa_c_enabled s ->
  sail_run handle (Sail.fetch tt) (s, mkSailPhysicalMemory rom ram) result final trace ->
  exists txns source final_tlb fetched,
    final = (fetched, mkSailPhysicalMemory rom ram) /\
    scalar_exact_board_fetch_match h s rom ram txns source result final_tlb fetched trace.
Proof.
  intros Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Hcoherent Halign HC Hrun.
  destruct (scalar_exact_board_even_fetch_total h s rom ram Hrel Hcache Hpaging Hsatp
    Hcontrols Hlegal Hcoherent Halign HC) as (txns & source & expected & tlb & fetched & canonical & Hmatch).
  pose proof Hmatch as (_ & _ & _ & Hcanonical & _).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hcanonical) as (-> & -> & ->).
  exists txns, source, tlb, fetched. now split.
Qed.
