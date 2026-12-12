(** Exact reset boundary after the fetch has replaced only the source I-cache
    and committed the resulting hart at slot 0. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge HartStateEquiv
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessSourceBoardMacro ScalarAccessDirectTranslationCache SailBoardInputs
  ScalarAccessBoardControls ScalarAccessBoardSoftwareMip BoardMisaPreservation
  WfiBoundary LrScEquiv ScalarAccessBoardICacheEviction.
Import ListNotations.
Open Scope Z_scope.

Lemma scalar_exact_board_reset_sync_cache_boundary ram disk sectors filled :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let hread := set_icache (set_tlb h (hart_tlb h)) filled in
  let sysread := scalar_source_board hread sys (sys_ram sys) in
  R_scalar_exact_board_boundary 0x80000000 sysread hread s.
Proof.
  intros sys h s hread sysread.
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors
    ltac:(lia)) as Hreset.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hreset.
  destruct Hreset as [Hsingle Hhart0 Hsbuf Hhart Hdevices Hcache Hcontrols
    Hsoftware Hwait Hreservation Hclock Hmisa Hmhartid].
  change (R_scalar_exact_board_boundary 0x80000000
    (scalar_source_board (set_icache h filled) sys (sys_ram sys))
    (set_icache h filled) s).
  constructor.
  - intros hid Hhid.
    unfold scalar_source_single_hart in *.
    change (<[0%nat := set_icache h filled]> (sys_harts sys) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle.
  - change (<[0%nat := set_icache h filled]> (sys_harts sys) !! 0%nat =
      Some (set_icache h filled)).
    apply lookup_insert_eq.
  - exact (R_hart_sbuf_nil _ _ (scalar_icache_eviction_preserves_hart_relation h s filled Hhart)).
  - exact (scalar_icache_eviction_preserves_hart_relation h s filled Hhart).
  - destruct Hdevices as [Hclint Hsig]. constructor; assumption.
  - change (R_scalar_direct_translation_cache (hart_tlb h) s). exact Hcache.
  - exact Hcontrols.
  - exact Hsoftware.
  - change (R_wfi_boundary h s). exact Hwait.
  - change (R_sail_reservation (hart_reservation h) s). exact Hreservation.
  - exact Hclock.
  - unfold sys_misa_profile, sys_misa_hart_map in *.
    intros hid h' Hlookup.
    change ((<[0%nat := set_icache h filled]> (sys_harts sys)) !! hid = Some h') in Hlookup.
    destruct (decide (hid = 0%nat)) as [-> | Hnonzero].
    + rewrite lookup_insert_eq in Hlookup. injection Hlookup as Hh'; subst h'.
      unfold set_icache. cbn [hart_csr].
      specialize (Hmisa 0%nat h Hhart0). exact Hmisa.
    + rewrite lookup_insert_ne in Hlookup by congruence.
      exact (Hmisa hid h' Hlookup).
  - exact Hmhartid.
Qed.
