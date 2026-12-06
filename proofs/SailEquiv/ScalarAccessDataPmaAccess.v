(** * Pointwise successful PMA checks for ordinary scalar data *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ScalarAccessSailPma.

Open Scope Z_scope.

(** A successful generated check at a particular address and width is enough
    to compose a RAM access, including when the two platforms have different
    region maps away from that access. *)
Definition scalar_data_pma_allows s (store : bool) (pa : paddr) width : Prop :=
  let addr := ST.Physaddr pa in
  let access := if store then ST.Store ST.Data else ST.Load ST.Data in
  let split := if Sail.is_aligned_paddr addr width then ST.CannotSplit else ST.CanSplit in
  exists trace,
    sail_run (with_registers reject_effects)
      (Sail.pmaCheck addr width access ST.PBMT_PMA false) s
      (Values.Ok (ST.Build_Phys_Mem_Access_Info split 0)) s trace.

Lemma scalar_data_pma_allows_from_related_regions cfg s (store : bool) pa width attrs :
  Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s) ->
  0 < width <= 8 ->
  bv_unsigned pa + width < 2 ^ 64 ->
  paddr_valid pa = true ->
  pma_check_range cfg pa width (if store then AccStore else AccLoad) false false = Some attrs ->
  scalar_data_pma_allows s store pa width.
Proof.
  intros Hregions Hwidth Hbound Hvalid Hpma.
  destruct (sail_scalar_pma_check_matches_source cfg s store pa width Hregions
    Hwidth Hbound Hvalid) as [tr Hrun].
  cbv zeta iota in Hrun. rewrite Hpma in Hrun.
  now exists tr.
Qed.
